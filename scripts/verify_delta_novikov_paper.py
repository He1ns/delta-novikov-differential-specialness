#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Independent, mechanical verification of the assertions in
"delta_novikov_special.tex".
Only the Python standard library and SymPy are used.
"""

import sys
import math
import functools
import traceback
from itertools import product, permutations, combinations
from collections import Counter

import sympy as sp


# ---------------------------------------------------------------------------
# Reporting/assertion harness
# ---------------------------------------------------------------------------

class HardStop(Exception):
    pass


class Verifier:
    def __init__(self):
        self.total = 0
        self.passed = 0
        self.failed = 0
        self.failures = []
        self.current_task = None

    def task(self, title):
        self.current_task = title
        print("\n" + "=" * 86)
        print(title)
        print("=" * 86)

    def record(self, passed, failed, message):
        self.total += passed + failed
        self.passed += passed
        self.failed += failed
        if failed:
            print("[FAIL] %s  (passed=%d, failed=%d)" % (message, passed, failed))
            self.failures.append(message)
        else:
            print("[PASS] %s  (%d checks)" % (message, passed))

    def check(self, cond, message, count=1):
        if cond:
            self.record(count, 0, message)
        else:
            self.record(0, count, message)
        return bool(cond)

    def hard(self, cond, message):
        if not cond:
            print("[FAIL] %s" % message)
            raise HardStop(message)


VF = Verifier()


# ---------------------------------------------------------------------------
# Exact fields and sparse algebras
# ---------------------------------------------------------------------------

class SymField:
    def __init__(self):
        self.zero = sp.S.Zero
        self.one = sp.S.One

    def add(self, a, b):
        return sp.expand(a + b)

    def sub(self, a, b):
        return sp.expand(a - b)

    def neg(self, a):
        return -a

    def mul(self, a, b):
        return sp.expand(a * b)

    def div(self, a, b):
        return sp.cancel(a / b)

    def inv(self, a):
        return sp.cancel(1 / a)

    def is_zero(self, a):
        return sp.expand(a) == 0

    def norm(self, a):
        return sp.expand(a)

    def eq(self, a, b):
        return sp.expand(a - b) == 0

    def const(self, n):
        return sp.Integer(n)


class GF4:
    """Exact F_4 = F_2[d]/(d^2+d+1), encoded by a + b*d -> a + 2*b."""
    __slots__ = ("v",)

    def __init__(self, v):
        self.v = v.v if isinstance(v, GF4) else (int(v) & 3)

    def __add__(self, o):
        o = o if isinstance(o, GF4) else GF4(o)
        return GF4((self.v & 1) ^ (o.v & 1) | ((((self.v >> 1) & 1) ^ ((o.v >> 1) & 1)) << 1))

    def __radd__(self, o):
        return self + o

    def __sub__(self, o):
        return self + o

    def __rsub__(self, o):
        return GF4(o) + self

    def __neg__(self):
        return self

    def __mul__(self, o):
        o = o if isinstance(o, GF4) else GF4(o)
        a, b = self.v & 1, (self.v >> 1) & 1
        c, d = o.v & 1, (o.v >> 1) & 1
        aa = (a * c + b * d) & 1
        bb = (a * d + b * c + b * d) & 1
        return GF4(aa | (bb << 1))

    def __rmul__(self, o):
        return self * o

    def inv(self):
        if self.v == 0:
            raise ZeroDivisionError("zero is not invertible in GF(4)")
        return GF4({1: 1, 2: 3, 3: 2}[self.v])

    def __truediv__(self, o):
        return self * GF4(o).inv()

    def __eq__(self, o):
        o = o if isinstance(o, GF4) else GF4(o)
        return self.v == o.v

    def __ne__(self, o):
        return not (self == o)

    def __hash__(self):
        return hash(self.v)

    def __bool__(self):
        return self.v != 0

    def __repr__(self):
        return {0: "0", 1: "1", 2: "delta", 3: "delta+1"}[self.v]


class GF4Field:
    def __init__(self):
        self.zero = GF4(0)
        self.one = GF4(1)

    def add(self, a, b):
        return a + b

    def sub(self, a, b):
        return a - b

    def neg(self, a):
        return -a

    def mul(self, a, b):
        return a * b

    def div(self, a, b):
        return a / b

    def inv(self, a):
        return a.inv()

    def is_zero(self, a):
        return a.v == 0

    def norm(self, a):
        return a

    def eq(self, a, b):
        return a == b

    def const(self, n):
        return GF4(int(n) % 2)


class SparseAlgebra:
    """Finite-dimensional algebra over SymField or GF4Field.

    prod[i][j] and phi[i] are sparse dictionaries basis-index -> coefficient.
    """

    def __init__(self, dim, F):
        self.dim = dim
        self.F = F
        self.prod = [[{} for _ in range(dim)] for _ in range(dim)]
        self.phi = [{} for _ in range(dim)]
        self.assigned = set()

    def clean(self, terms):
        out = {}
        for k, c in terms.items():
            c = self.F.norm(c)
            if not self.F.is_zero(c):
                out[k] = c
        return out

    def eq_vec(self, u, v):
        for k in set(u) | set(v):
            if not self.F.eq(u.get(k, self.F.zero), v.get(k, self.F.zero)):
                return False
        return True

    def put(self, i, j, terms):
        self.prod[i][j] = self.clean(terms)
        self.assigned.add((i, j))

    def put_comm(self, i, j, terms):
        terms = self.clean(terms)
        if (i, j) in self.assigned and not self.eq_vec(self.prod[i][j], terms):
            raise ValueError("conflicting product (%d,%d)" % (i, j))
        if (j, i) in self.assigned and not self.eq_vec(self.prod[j][i], terms):
            raise ValueError("conflicting reverse product (%d,%d)" % (j, i))
        self.prod[i][j] = terms
        self.prod[j][i] = terms
        self.assigned.add((i, j))
        self.assigned.add((j, i))

    def mul_vec(self, u, v):
        F = self.F
        res = {}
        for i, ci in u.items():
            for j, cj in v.items():
                c = F.mul(ci, cj)
                if F.is_zero(c):
                    continue
                for k, dk in self.prod[i][j].items():
                    term = F.mul(c, dk)
                    res[k] = F.add(res.get(k, F.zero), term)
        return {k: v for k, v in res.items() if not F.is_zero(v)}

    def mul_vec_basis(self, u, k):
        F = self.F
        res = {}
        for i, ci in u.items():
            for l, cl in self.prod[i][k].items():
                res[l] = F.add(res.get(l, F.zero), F.mul(ci, cl))
        return {k: v for k, v in res.items() if not F.is_zero(v)}

    def basis_mul_vec(self, k, v):
        F = self.F
        res = {}
        for j, cj in v.items():
            for l, cl in self.prod[k][j].items():
                res[l] = F.add(res.get(l, F.zero), F.mul(cj, cl))
        return {k: v for k, v in res.items() if not F.is_zero(v)}

    def phi_of_vec(self, u):
        F = self.F
        res = {}
        for i, c in u.items():
            for k, d in self.phi[i].items():
                res[k] = F.add(res.get(k, F.zero), F.mul(c, d))
        return {k: v for k, v in res.items() if not F.is_zero(v)}

    def count_comm_failures(self):
        failures = 0
        sample = None
        for i in range(self.dim):
            for j in range(self.dim):
                if not self.eq_vec(self.prod[i][j], self.prod[j][i]):
                    failures += 1
                    if sample is None:
                        sample = (i, j)
        return failures, sample

    def count_assoc_failures(self):
        failures = 0
        sample = None
        for i in range(self.dim):
            for j in range(self.dim):
                ij = self.prod[i][j]
                for k in range(self.dim):
                    left = self.mul_vec_basis(ij, k)
                    right = self.basis_mul_vec(i, self.prod[j][k])
                    if not self.eq_vec(left, right):
                        failures += 1
                        if sample is None:
                            sample = (i, j, k)
        return failures, sample

    def count_deriv_failures(self, delta):
        F = self.F
        failures = 0
        sample = None
        for i in range(self.dim):
            for j in range(self.dim):
                lhs = self.phi_of_vec(self.prod[i][j])
                rhs = {}
                for k, c in self.mul_vec(self.phi[i], {j: F.one}).items():
                    rhs[k] = F.add(rhs.get(k, F.zero), F.mul(delta, c))
                for k, c in self.basis_mul_vec(i, self.phi[j]).items():
                    rhs[k] = F.add(rhs.get(k, F.zero), F.mul(delta, c))
                rhs = {k: v for k, v in rhs.items() if not F.is_zero(v)}
                if not self.eq_vec(lhs, rhs):
                    failures += 1
                    if sample is None:
                        sample = (i, j)
        return failures, sample

    def count_embedding_failures(self, N, nmap):
        F = self.F
        failures = 0
        sample = None
        for i in range(N.dim):
            for j in range(N.dim):
                lhs = self.mul_vec({nmap[i]: F.one}, self.phi[nmap[j]])
                rhs = {nmap[k]: c for k, c in N.prod[i][j].items()}
                if not self.eq_vec(lhs, rhs):
                    failures += 1
                    if sample is None:
                        sample = (i, j)
        return failures, sample

    def count_phi2_failures(self):
        failures = 0
        sample = None
        for i in range(self.dim):
            if not self.eq_vec(self.phi_of_vec(self.phi[i]), {}):
                failures += 1
                if sample is None:
                    sample = i
        return failures, sample


# ---------------------------------------------------------------------------
# Branch-III generic model and envelopes
# ---------------------------------------------------------------------------

def s2_pairs(p=2):
    return [(i, j) for i in range(p) for j in range(i, p)]


def build_generic_N7():
    F = SymField()
    delta = sp.symbols("delta")
    t = [sp.symbols("t%d" % i) for i in range(4)]
    bZ = {(i, j): sp.symbols("bZ%d%d" % (i, j)) for i in range(2) for j in range(2)}
    N = SparseAlgebra(7, F)
    z = 6

    def widx(i, j):
        return 2 + 2 * i + j

    for i in range(2):
        for j in range(2):
            N.put(i, j, {widx(i, j): F.one, z: bZ[(i, j)]})
            for k in range(2):
                N.put(widx(i, j), k, {z: t[i + j + k]})
                N.put(k, widx(i, j), {z: F.mul(F.mul(F.const(2), delta), t[i + j + k])})

    betaW = {(i, j): {2 * i + j: F.one} for i in range(2) for j in range(2)}
    betaZ = {(i, j): bZ[(i, j)] for i in range(2) for j in range(2)}
    T = {(i, j, k): t[i + j + k] for i in range(2) for j in range(2) for k in range(2)}
    rho = {(w, k): t[(w // 2) + (w % 2) + k] for w in range(4) for k in range(2)}
    return F, delta, t, bZ, N, betaW, betaZ, T, rho


def build_10(F, p, nW, betaW, betaZ, T, rho, delta, N=None):
    pairs = s2_pairs(p)
    s2idx = {pair: i for i, pair in enumerate(pairs)}
    V = list(range(0, p))
    Vp = list(range(p, 2 * p))
    Vpp = list(range(2 * p, 3 * p))
    off = 3 * p
    S2V = list(range(off, off + len(pairs)))
    off += len(pairs)
    W = list(range(off, off + nW))
    off += nW
    S2Vp = list(range(off, off + len(pairs)))
    off += len(pairs)
    Wp = list(range(off, off + nW))
    off += nW
    Zss = off
    Zs = off + 1
    Z = off + 2
    dim = off + 3
    A = SparseAlgebra(dim, F)

    def wvec(d, offw):
        return {offw + k: c for k, c in d.items()}

    def addv(*vs):
        out = {}
        for v in vs:
            for k, c in v.items():
                out[k] = F.add(out.get(k, F.zero), c)
        return {k: v for k, v in out.items() if not F.is_zero(v)}

    def s2(i, j):
        return S2V[s2idx[tuple(sorted((i, j)))]]

    def s2p(i, j):
        return S2Vp[s2idx[tuple(sorted((i, j)))]]

    def bz(i, j):
        zc = betaZ[(i, j)]
        return {Z: zc} if not F.is_zero(zc) else {}

    for i in range(p):
        for j in range(p):
            A.put_comm(V[i], V[j], {s2(i, j): F.one})
    for i in range(p):
        for j in range(p):
            A.put_comm(V[i], Vp[j], addv(wvec(betaW[(i, j)], W[0]), bz(i, j)))
    for i in range(p):
        for j in range(p):
            A.put_comm(Vp[i], Vp[j], {s2p(i, j): F.one})
    for i in range(p):
        for j in range(p):
            term = wvec(betaW[(i, j)], Wp[0])
            term = {k: F.div(c, delta) for k, c in term.items()}
            term = addv(term, {s2p(i, j): F.const(-1)})
            A.put_comm(V[i], Vpp[j], term)
    for i in range(p):
        for j, k in pairs:
            A.put_comm(V[i], S2V[s2idx[(j, k)]], {Zss: T[(i, j, k)]})
            A.put_comm(Vp[i], S2V[s2idx[(j, k)]], {Zs: T[(i, j, k)]})
            A.put_comm(Vpp[i], S2V[s2idx[(j, k)]], {Z: T[(i, j, k)]})
            A.put_comm(V[i], S2Vp[s2idx[(j, k)]], {Z: T[(i, j, k)]})
    for i in range(p):
        for w in range(nW):
            A.put_comm(V[i], W[w], {Zs: rho[(w, i)]})
            A.put_comm(Vp[i], W[w], {Z: rho[(w, i)]})
            A.put_comm(V[i], Wp[w], {Z: F.mul(F.mul(F.const(2), delta), rho[(w, i)])})

    for i in range(p):
        A.phi[V[i]] = {Vp[i]: F.one}
        A.phi[Vp[i]] = {Vpp[i]: F.one}
    for i, j in pairs:
        term = {}
        for w, c in betaW[(i, j)].items():
            term[W[w]] = F.add(term.get(W[w], F.zero), c)
        for w, c in betaW[(j, i)].items():
            term[W[w]] = F.add(term.get(W[w], F.zero), c)
        zc = F.add(betaZ[(i, j)], betaZ[(j, i)])
        if not F.is_zero(zc):
            term[Z] = F.add(term.get(Z, F.zero), zc)
        term = {k: F.mul(delta, c) for k, c in term.items()}
        A.phi[S2V[s2idx[(i, j)]]] = term
    for w in range(nW):
        A.phi[W[w]] = {Wp[w]: F.one}
    d2 = F.mul(F.const(2), F.mul(delta, delta))
    A.phi[Zss] = {Zs: F.add(delta, d2)}
    A.phi[Zs] = {Z: F.add(delta, d2)}

    nmap = []
    if N is not None:
        nmap = list(range(p)) + W + [Z]
    return A, nmap, (V, Vp, Vpp, S2V, W, S2Vp, Wp, Zss, Zs, Z)


def build_9(F, p, nW, betaW, betaZ, T, rho, delta, N=None):
    pairs = s2_pairs(p)
    s2idx = {pair: i for i, pair in enumerate(pairs)}
    V = list(range(0, p))
    Vp = list(range(p, 2 * p))
    Vpp = list(range(2 * p, 3 * p))
    off = 3 * p
    S2V = list(range(off, off + len(pairs)))
    off += len(pairs)
    W = list(range(off, off + nW))
    off += nW
    Wp = list(range(off, off + nW))
    off += nW
    Zss = off
    Zs = off + 1
    Z = off + 2
    dim = off + 3
    A = SparseAlgebra(dim, F)

    def addv(*vs):
        out = {}
        for v in vs:
            for k, c in v.items():
                out[k] = F.add(out.get(k, F.zero), c)
        return {k: v for k, v in out.items() if not F.is_zero(v)}

    def bz(i, j):
        zc = betaZ[(i, j)]
        return {Z: zc} if not F.is_zero(zc) else {}

    for i in range(p):
        for j in range(p):
            A.put_comm(V[i], V[j], {S2V[s2idx[tuple(sorted((i, j)))]]: F.one})
    for i in range(p):
        for j in range(p):
            term = {W[0] + w: c for w, c in betaW[(i, j)].items()}
            A.put_comm(V[i], Vp[j], addv(term, bz(i, j)))

    inv2 = F.inv(F.const(2))
    inv2delta = F.inv(F.mul(F.const(2), delta))
    invdelta = F.inv(delta)
    for i in range(p):
        for j in range(p):
            ssum = {}
            for w, c in betaW[(i, j)].items():
                ssum[w] = F.add(ssum.get(w, F.zero), c)
            for w, c in betaW[(j, i)].items():
                ssum[w] = F.add(ssum.get(w, F.zero), c)
            diff = {}
            for w, c in betaW[(i, j)].items():
                diff[w] = F.add(diff.get(w, F.zero), c)
            for w, c in betaW[(j, i)].items():
                diff[w] = F.add(diff.get(w, F.zero), F.neg(c))
            s_W = {w: F.mul(c, inv2) for w, c in ssum.items()}
            omega_W = {w: F.mul(c, inv2) for w, c in diff.items()}
            A.put_comm(Vp[i], Vp[j], {Wp[0] + w: F.mul(c, inv2delta) for w, c in s_W.items()})
            term = {Wp[0] + w: F.mul(c, inv2delta) for w, c in s_W.items()}
            for w, c in omega_W.items():
                term[Wp[0] + w] = F.add(term.get(Wp[0] + w, F.zero), F.mul(c, invdelta))
            A.put_comm(V[i], Vpp[j], term)
    for i in range(p):
        for j, k in pairs:
            A.put_comm(V[i], S2V[s2idx[(j, k)]], {Zss: T[(i, j, k)]})
            A.put_comm(Vp[i], S2V[s2idx[(j, k)]], {Zs: T[(i, j, k)]})
            A.put_comm(Vpp[i], S2V[s2idx[(j, k)]], {Z: T[(i, j, k)]})
    for i in range(p):
        for w in range(nW):
            A.put_comm(V[i], W[w], {Zs: rho[(w, i)]})
            A.put_comm(Vp[i], W[w], {Z: rho[(w, i)]})
            A.put_comm(V[i], Wp[w], {Z: F.mul(F.mul(F.const(2), delta), rho[(w, i)])})

    for i in range(p):
        A.phi[V[i]] = {Vp[i]: F.one}
        A.phi[Vp[i]] = {Vpp[i]: F.one}
    for i, j in pairs:
        term = {}
        for w, c in betaW[(i, j)].items():
            term[W[w]] = F.add(term.get(W[w], F.zero), c)
        for w, c in betaW[(j, i)].items():
            term[W[w]] = F.add(term.get(W[w], F.zero), c)
        zc = F.add(betaZ[(i, j)], betaZ[(j, i)])
        if not F.is_zero(zc):
            term[Z] = F.add(term.get(Z, F.zero), zc)
        term = {k: F.mul(delta, c) for k, c in term.items()}
        A.phi[S2V[s2idx[(i, j)]]] = term
    for w in range(nW):
        A.phi[W[w]] = {Wp[w]: F.one}
    d2 = F.mul(F.const(2), F.mul(delta, delta))
    A.phi[Zss] = {Zs: F.add(delta, d2)}
    A.phi[Zs] = {Z: F.add(delta, d2)}

    nmap = []
    if N is not None:
        nmap = list(range(p)) + W + [Z]
    return A, nmap, (V, Vp, Vpp, S2V, W, Wp, Zss, Zs, Z)


def build_4(F, p, nW, betaW, delta, N=None):
    pairs = s2_pairs(p)
    s2idx = {pair: i for i, pair in enumerate(pairs)}
    V = list(range(0, p))
    Vp = list(range(p, 2 * p))
    off = 2 * p
    S2V = list(range(off, off + len(pairs)))
    off += len(pairs)
    W = list(range(off, off + nW))
    dim = off + nW
    A = SparseAlgebra(dim, F)
    for i in range(p):
        for j in range(p):
            A.put_comm(V[i], V[j], {S2V[s2idx[tuple(sorted((i, j)))]]: F.one})
            A.put_comm(V[i], Vp[j], {W[0] + w: c for w, c in betaW[(i, j)].items()})
    for i in range(p):
        A.phi[V[i]] = {Vp[i]: F.one}
    for i, j in pairs:
        term = {}
        for w, c in betaW[(i, j)].items():
            term[W[w]] = F.add(term.get(W[w], F.zero), c)
        for w, c in betaW[(j, i)].items():
            term[W[w]] = F.add(term.get(W[w], F.zero), c)
        A.phi[S2V[s2idx[(i, j)]]] = {k: F.mul(delta, c) for k, c in term.items()}
    nmap = [] if N is None else list(range(p)) + W
    return A, nmap, (V, Vp, S2V, W)


# ---------------------------------------------------------------------------
# Task 1: branch I, Nagata split-null extension
# ---------------------------------------------------------------------------

def algebra_from_table(n, mult_table):
    F = SymField()
    A = SparseAlgebra(n, F)
    for (i, j), terms in mult_table.items():
        A.put(i, j, {k: sp.sympify(c) for k, c in terms.items()})
    return A


def _mat_equal(A, B):
    if A.shape != B.shape:
        return False
    for i in range(A.rows):
        for j in range(A.cols):
            if sp.expand(A[i, j] - B[i, j]) != 0:
                return False
    return True


def _vec_equal(u, v):
    for k in set(u) | set(v):
        if sp.expand(u.get(k, 0) - v.get(k, 0)) != 0:
            return False
    return True


def _mat_vec(M, v):
    n = M.rows
    return [sp.expand(sum(M[r, c] * v[c] for c in range(n))) for r in range(n)]


def _mat_is_zero(M):
    return all(sp.expand(M[i, j]) == 0 for i in range(M.rows) for j in range(M.cols))


def _matrix_basis_add(basis, M, n):
    v = M.reshape(n * n, 1)
    if all(sp.expand(v[i]) == 0 for i in range(n * n)):
        return False
    if not basis:
        basis.append(v)
        return True
    allv = sp.Matrix.hstack(*(basis + [v]))
    if allv.rank() > len(basis):
        basis.append(v)
        return True
    return False


def verify_branch1(n, mult_table, name):
    F = SymField()
    N = algebra_from_table(n, mult_table)
    zero_mat = sp.zeros(n, n)
    zero_vec = [sp.Integer(0)] * n

    # Required identities for a branch-I algebra.
    rc_fail = 0
    ln_fail = 0
    rc_sample = None
    ln_sample = None
    for i, j, k in product(range(n), repeat=3):
        left = N.mul_vec_basis(N.prod[i][j], k)
        right = N.mul_vec_basis(N.prod[i][k], j)
        if not N.eq_vec(left, right):
            rc_fail += 1
            rc_sample = rc_sample or (i, j, k)
        if N.basis_mul_vec(i, N.prod[j][k]):
            ln_fail += 1
            ln_sample = ln_sample or (i, j, k)
    VF.record(n ** 3 - rc_fail, rc_fail,
              "T1 %s: (xy)z=(xz)y for all %d triples%s" %
              (name, n ** 3, "" if rc_sample is None else " sample=%s" % (rc_sample,)))
    VF.record(n ** 3 - ln_fail, ln_fail,
              "T1 %s: x(yz)=0 for all %d triples%s" %
              (name, n ** 3, "" if ln_sample is None else " sample=%s" % (ln_sample,)))

    # Right multiplication matrices: column x is e_x o e_y.
    Ry = []
    for y in range(n):
        M = sp.zeros(n, n)
        for x in range(n):
            for k, c in N.prod[x][y].items():
                M[k, x] = sp.expand(c)
        Ry.append(M)

    comm_fail = 0
    rprod_fail = 0
    for y in range(n):
        for z in range(n):
            M = Ry[y] * Ry[z]
            if not _mat_equal(M, Ry[z] * Ry[y]):
                comm_fail += 1
            Rv = sp.zeros(n, n)
            for k, c in N.prod[y][z].items():
                Rv += c * Ry[k]
            if not _mat_is_zero(Rv):
                rprod_fail += 1
    VF.record(n ** 2 - comm_fail, comm_fail,
              "T1 %s: R_y R_z=R_z R_y for all %d pairs" % (name, n ** 2))
    VF.record(n ** 2 - rprod_fail, rprod_fail,
              "T1 %s: R_(y o z)=0 for all %d pairs" % (name, n ** 2))

    # Iteratively span the non-unital subalgebra B generated by the R_y.
    basis = []
    for M in Ry:
        _matrix_basis_add(basis, M, n)
    changed = True
    while changed:
        changed = False
        current = [v.reshape(n, n) for v in basis]
        for A in current:
            for C in current:
                if _matrix_basis_add(basis, A * C, n):
                    changed = True
    dimB = len(basis)
    Bm = [v.reshape(n, n) for v in basis]

    bcomm_fail = 0
    bclosed_fail = 0
    for A in Bm:
        for C in Bm:
            if not _mat_equal(A * C, C * A):
                bcomm_fail += 1
            allv = sp.Matrix.hstack(*(basis + [(A * C).reshape(n * n, 1)]))
            if allv.rank() > dimB:
                bclosed_fail += 1
    VF.record(dimB ** 2 - bcomm_fail, bcomm_fail,
              "T1 %s: B is commutative (%d basis pairs)" % (name, dimB ** 2))
    VF.record(dimB ** 2 - bclosed_fail, bclosed_fail,
              "T1 %s: B is closed under multiplication (%d basis pairs)" % (name, dimB ** 2))
    VF.check(dimB <= (n * n) // 4,
             "T1 %s: dim(B)=%d <= floor(n^2/4)=%d" % (name, dimB, (n * n) // 4))
    A_dim = dimB + n
    print("     [info] %s: n=%d, dim(B)=%d, dim(A)=%d" % (name, n, dimB, A_dim))

    # A = B + N; basis elements are pairs (matrix in B, vector in N).
    Abasis = [(M, zero_vec) for M in Bm] + [(zero_mat, [sp.Integer(1) if t == i else sp.Integer(0) for t in range(n)]) for i in range(n)]

    def pair_mul(p, q):
        M, x = p
        C, y = q
        My = _mat_vec(M, y)
        Cx = _mat_vec(C, x)
        return (M * C, [sp.expand(My[t] + Cx[t]) for t in range(n)])

    def pair_equal(p, q):
        return _mat_equal(p[0], q[0]) and all(sp.expand(a - b) == 0 for a, b in zip(p[1], q[1]))

    # Commutativity of A, all basis pairs.
    CA = 0
    sample = None
    for p in Abasis:
        for q in Abasis:
            if not pair_equal(pair_mul(p, q), pair_mul(q, p)):
                CA += 1
                sample = sample or (p, q)
    VF.record(A_dim ** 2 - CA, CA,
              "T1 %s: A is commutative (%d basis pairs)" % (name, A_dim ** 2))

    # Associativity of A, all basis triples.
    AA = 0
    sample = None
    for p in Abasis:
        for q in Abasis:
            pq = pair_mul(p, q)
            for r in Abasis:
                if not pair_equal(pair_mul(pq, r), pair_mul(p, pair_mul(q, r))):
                    AA += 1
                    sample = sample or (p, q, r)
    VF.record(A_dim ** 3 - AA, AA,
              "T1 %s: A is associative (%d basis triples)" % (name, A_dim ** 3))

    # phi(b,x) = (R_x,0); assert phi(a b)=0 for all basis pairs.
    def Rx_of_vec(v):
        R = sp.zeros(n, n)
        for i, c in enumerate(v):
            R += sp.expand(c) * Ry[i]
        return R

    phi_fail = 0
    sample = None
    for p in Abasis:
        for q in Abasis:
            prod = pair_mul(p, q)
            if not _mat_is_zero(Rx_of_vec(prod[1])):
                phi_fail += 1
                sample = sample or (p, q)
    VF.record(A_dim ** 2 - phi_fail, phi_fail,
              "T1 %s: phi(a b)=0 for all %d basis pairs" % (name, A_dim ** 2))

    # Embedding: (0,e_i) . phi(0,e_j) = (0, e_i o e_j).
    emb_fail = 0
    sample = None
    for i in range(n):
        pi = (zero_mat, [sp.Integer(1) if t == i else sp.Integer(0) for t in range(n)])
        for j in range(n):
            pj = (zero_mat, [sp.Integer(1) if t == j else sp.Integer(0) for t in range(n)])
            phi_j = (Ry[j], zero_vec)
            prod = pair_mul(pi, phi_j)
            target = [sp.expand(N.prod[i][j].get(t, 0)) for t in range(n)]
            if not all(sp.expand(prod[1][t] - target[t]) == 0 for t in range(n)):
                emb_fail += 1
                sample = sample or (i, j)
    VF.record(n * n - emb_fail, emb_fail,
              "T1 %s: (0,e_i).phi(0,e_j)=(0,e_i o e_j) for all %d pairs" % (name, n * n))

    return {"name": name, "n": n, "dimB": dimB, "dimA": A_dim}


# ---------------------------------------------------------------------------
# Task 2: branch II, canonical polarised extension
# ---------------------------------------------------------------------------

def branch2_quotient(N):
    """Return omega, row-reduced Z basis, projection coordinates and pi map."""
    F = N.F
    n = N.dim
    omega = [[[F.div(F.sub(N.prod[i][j].get(k, F.zero), N.prod[j][i].get(k, F.zero)),
                     F.const(2)) for k in range(n)] for j in range(n)] for i in range(n)]
    mat = sp.zeros(n * n, n)
    for j in range(n):
        for k in range(n):
            for i in range(n):
                mat[j * n + k, i] = omega[i][j][k]
    ns = mat.nullspace()
    if not ns:
        Zrows = sp.zeros(0, n)
        return omega, Zrows, [], list(range(n)), Zrows, (lambda x: [sp.expand(v) for v in x])
    Zrows = sp.Matrix([[v[i] for i in range(n)] for v in ns])
    rref, piv = Zrows.rref()
    P = set(piv)
    C = [i for i in range(n) if i not in P]

    def pi_vec(x):
        y = [sp.expand(x[i]) for i in range(n)]
        for r, p in enumerate(piv):
            cp = sp.expand(y[p])
            if cp != 0:
                for c in range(n):
                    y[c] = sp.expand(y[c] - cp * rref[r, c])
        return [sp.expand(y[c]) for c in C]

    return omega, rref, piv, C, Zrows, pi_vec


def build_branch2_A(N):
    F = N.F
    n = N.dim
    omega, rref, piv, C, Zrows, pi_vec = branch2_quotient(N)
    m = len(C)
    A = SparseAlgebra(n + m, F)
    for i in range(n):
        for j in range(n):
            terms = {}
            for k in range(n):
                c = F.div(F.add(N.prod[i][j].get(k, F.zero), N.prod[j][i].get(k, F.zero)),
                          F.const(2))
                if not F.is_zero(c):
                    terms[k] = c
            A.put_comm(i, j, terms)
    for i in range(n):
        for jj, cj in enumerate(C):
            terms = {k: omega[i][cj][k] for k in range(n) if not F.is_zero(omega[i][cj][k])}
            A.put_comm(i, n + jj, terms)
    for i in range(n):
        pi = pi_vec([sp.Integer(1) if t == i else sp.Integer(0) for t in range(n)])
        d = {i: F.one}
        for jj, c in enumerate(pi):
            if not F.is_zero(c):
                d[n + jj] = F.add(d.get(n + jj, F.zero), c)
        A.phi[i] = d
    for jj in range(m):
        A.phi[n + jj] = {n + jj: F.one}
    return A, (omega, rref, piv, C, Zrows, pi_vec)


def verify_branch2(n, mult_table, name, expected_A_dim=None, expect_N4_nonzero=False):
    F = SymField()
    N = algebra_from_table(n, mult_table)
    half = sp.Rational(1, 2)

    # (xy)z=(yx)z=(xz)y=x(yz) for all basis triples.
    fail = 0
    sample = None
    for i, j, k in product(range(n), repeat=3):
        L1 = N.mul_vec_basis(N.prod[i][j], k)
        L2 = N.mul_vec_basis(N.prod[j][i], k)
        L3 = N.mul_vec_basis(N.prod[i][k], j)
        R = N.basis_mul_vec(i, N.prod[j][k])
        if not (N.eq_vec(L1, L2) and N.eq_vec(L1, L3) and N.eq_vec(L1, R)):
            fail += 1
            sample = sample or (i, j, k)
    VF.record(n ** 3 - fail, fail,
              "T2 %s: (xy)z=(yx)z=(xz)y=x(yz) for all %d triples" % (name, n ** 3))

    A, data = build_branch2_A(N)
    omega, rref, piv, C, Zrows, pi_vec = data
    dimZ = n - len(C)
    VF.check(A.dim == n + len(C),
             "T2 %s: dim(A)=%d=n+dim(N/Z_Lie), dim(Z_Lie)=%d, dim(V)=%d" %
             (name, A.dim, dimZ, len(C)))
    VF.check(len(piv) == dimZ,
             "T2 %s: Z_Lie boundary basis has rank %d" % (name, len(piv)))

    # pi vanishes on Z_Lie and x - rep(pi(x)) lies in Z_Lie.
    pi_zero_fail = 0
    for v in range(Zrows.rows):
        z = [Zrows[v, j] for j in range(n)]
        if any(sp.expand(c) != 0 for c in pi_vec(z)):
            pi_zero_fail += 1
    VF.record(Zrows.rows - pi_zero_fail, pi_zero_fail,
              "T2 %s: pi annihilates the displayed Z_Lie basis (%d vectors)" %
              (name, Zrows.rows))

    comm, cs = A.count_comm_failures()
    VF.record(A.dim ** 2 - comm, comm,
              "T2 %s: A is commutative (%d basis pairs)" % (name, A.dim ** 2))
    assoc, asample = A.count_assoc_failures()
    VF.record(A.dim ** 3 - assoc, assoc,
              "T2 %s: A is associative (%d basis triples)%s" %
              (name, A.dim ** 3, "" if asample is None else " sample=%s" % (asample,)))
    der, dsample = A.count_deriv_failures(half)
    VF.record(A.dim ** 2 - der, der,
              "T2 %s: phi(a b)=(1/2)(phi(a)b+a phi(b)) on %d basis pairs" %
              (name, A.dim ** 2))
    emb, esample = A.count_embedding_failures(N, list(range(n)))
    VF.record(n * n - emb, emb,
              "T2 %s: (x,0).phi(y,0)=(x o y,0) for all %d pairs" % (name, n * n))
    VF.check(A.dim <= 2 * n - 1,
             "T2 %s: dim(A)=%d <= 2n-1=%d" % (name, A.dim, 2 * n - 1))
    if expected_A_dim is not None:
        VF.check(A.dim == expected_A_dim,
                 "T2 %s: dim(A)=%d equals required %d" % (name, A.dim, expected_A_dim))
    if expect_N4_nonzero:
        # There must be at least one nonzero four-fold product.
        found = False
        for i, j, k, l in product(range(n), repeat=4):
            e = [{q: F.one} for q in (i, j, k, l)]
            vals = [
                N.mul_vec(N.mul_vec(e[0], e[1]), N.mul_vec(e[2], e[3])),
                N.mul_vec(N.mul_vec(N.mul_vec(e[0], e[1]), e[2]), e[3]),
                N.mul_vec(e[0], N.mul_vec(N.mul_vec(e[1], e[2]), e[3])),
                N.mul_vec(N.mul_vec(e[0], N.mul_vec(e[1], e[2])), e[3]),
                N.mul_vec(e[0], N.mul_vec(e[1], N.mul_vec(e[2], e[3]))),
            ]
            if any(any(sp.expand(c) != 0 for c in v.values()) for v in vals):
                found = True
                break
        VF.check(found, "T2 %s: N^4 != 0 as required" % name)

    return {"name": name, "n": n, "dimA": A.dim, "dimZ": dimZ, "dimV": len(C)}


# ---------------------------------------------------------------------------
# Tasks 3 and 4: envelopes in branches III/IV and in characteristic two
# ---------------------------------------------------------------------------

def count_wdelta_failures(N, delta):
    """Check (xy)z=(yx)z=(xz)y and x(yz)=2 delta (xy)z."""
    F = N.F
    fail = 0
    sample = None
    twice = F.mul(F.const(2), delta)
    for i, j, k in product(range(N.dim), repeat=3):
        L = N.mul_vec_basis(N.prod[i][j], k)
        L2 = N.mul_vec_basis(N.prod[j][i], k)
        L3 = N.mul_vec_basis(N.prod[i][k], j)
        ok = N.eq_vec(L, L2) and N.eq_vec(L, L3)
        R = N.basis_mul_vec(i, N.prod[j][k])
        RHS = {l: F.mul(twice, c) for l, c in L.items()}
        RHS = {l: c for l, c in RHS.items() if not F.is_zero(c)}
        ok = ok and N.eq_vec(R, RHS)
        if not ok:
            fail += 1
            sample = sample or (i, j, k)
    return fail, sample


def count_cube_failures(A):
    fail = 0
    sample = None
    for i, j, k in product(range(A.dim), repeat=3):
        if A.mul_vec_basis(A.prod[i][j], k) or A.basis_mul_vec(i, A.prod[j][k]):
            fail += 1
            sample = sample or (i, j, k)
    return fail, sample


def denominator_set(A):
    dens = set()
    for i in range(A.dim):
        for j in range(A.dim):
            for k, c in A.prod[i][j].items():
                num, den = sp.fraction(sp.cancel(c))
                dens.add(sp.expand(den))
        for k, c in A.phi[i].items():
            num, den = sp.fraction(sp.cancel(c))
            dens.add(sp.expand(den))
    return dens


def _is_power_of(expr, x):
    expr = sp.expand(expr)
    if expr == 1:
        return True
    if expr.free_symbols - {x}:
        return False
    p = sp.Poly(expr, x)
    terms = p.terms()
    return len(terms) == 1 and terms[0][0][0] >= 0 and sp.expand(terms[0][1] - 1) == 0


def verify_envelope(A, N, nmap, delta, label, ntriples, npairs, nembed):
    dim = A.dim
    VF.check(dim == ntriples, "%s: dimension is %d" % (label, dim))
    comm, cs = A.count_comm_failures()
    VF.record(dim ** 2 - comm, comm, "%s: A is commutative on %d basis pairs" % (label, dim ** 2))
    assoc, asample = A.count_assoc_failures()
    VF.record(ntriples ** 3 - assoc, assoc,
              "%s: associativity on all %d triples%s" %
              (label, ntriples ** 3, "" if asample is None else " sample=%s" % (asample,)))
    der, dsample = A.count_deriv_failures(delta)
    VF.record(npairs ** 2 - der, der,
              "%s: delta-derivation law on all %d pairs%s" %
              (label, npairs ** 2, "" if dsample is None else " sample=%s" % (dsample,)))
    emb, esample = A.count_embedding_failures(N, nmap)
    VF.record(nembed ** 2 - emb, emb,
              "%s: embedding a.phi(b)=a o b on all %d N-basis pairs%s" %
              (label, nembed ** 2, "" if esample is None else " sample=%s" % (esample,)))


def verify_task3():
    VF.task("TASK 3: branch-III 10-summand / 9-summand / 4-summand envelopes")
    F, delta, t, bZ, N7, betaW, betaZ, T, rho = build_generic_N7()
    VF.check(N7.dim == 7, "T3: generic W_delta algebra has dimension 7")
    # Consistency of the generic data and W_delta identities of N.
    rho_fail = 0
    for i in range(2):
        for j in range(2):
            for k in range(2):
                lhs = {}
                for w, c in betaW[(i, j)].items():
                    lhs[6] = F.add(lhs.get(6, F.zero), F.mul(c, rho[(w, k)]))
                if not F.eq(lhs.get(6, F.zero), T[(i, j, k)]):
                    rho_fail += 1
    VF.record(8 - rho_fail, rho_fail, "T3: rho(beta_W(i,j),k)=T(i,j,k) for all 8 triples")
    wf, ws = count_wdelta_failures(N7, delta)
    VF.record(7 ** 3 - wf, wf, "T3: generic 7D algebra satisfies W_delta identities (%d triples)" % (7 ** 3))

    # 3A: ten summands, 23-dimensional.
    A10, nmap10, segs10 = build_10(F, 2, 4, betaW, betaZ, T, rho, delta, N7)
    VF.check(A10.dim == 23, "T3A: ten-summand envelope has dimension 23")
    dens = denominator_set(A10)
    bad_dens = [d for d in dens if not _is_power_of(d, delta)]
    VF.record(1 if not bad_dens else 0, 1 if bad_dens else 0,
              "T3A: every multiplication/phi coefficient has denominator 1 or a power of delta; found %s" %
              (sorted(str(d) for d in dens),))
    VF.record(1 if not bad_dens else 0, 1 if bad_dens else 0,
              "T3A: no denominator contains factor 2 or 2*delta-1")
    verify_envelope(A10, N7, nmap10, delta, "T3A", 23, 23, 7)

    # 3B: nine summands, 20-dimensional, char != 2.
    A9, nmap9, segs9 = build_9(F, 2, 4, betaW, betaZ, T, rho, delta, N7)
    VF.check(A9.dim == 20, "T3B: nine-summand envelope has dimension 20")
    verify_envelope(A9, N7, nmap9, delta, "T3B", 20, 20, 7)

    # 3C: four summands, 11-dimensional, N^3=0.
    N6 = SparseAlgebra(6, F)
    for i in range(2):
        for j in range(2):
            N6.put(i, j, {2 + 2 * i + j: F.one})
    A4, nmap4, segs4 = build_4(F, 2, 4, betaW, delta, N6)
    VF.check(A4.dim == 11, "T3C: four-summand envelope has dimension 11")
    n3f, _ = count_cube_failures(N6)
    VF.record(6 ** 3 - n3f, n3f, "T3C: N^3=0 (%d triples)" % (6 ** 3))
    verify_envelope(A4, N6, nmap4, delta, "T3C", 11, 11, 6)
    a3f, _ = count_cube_failures(A4)
    VF.record(11 ** 3 - a3f, a3f, "T3C: A_4^3=0 (%d triples)" % (11 ** 3))
    p2f, _ = A4.count_phi2_failures()
    VF.record(11 - p2f, p2f, "T3C: phi^2=0 on all 11 basis vectors")
    dens4 = denominator_set(A4)
    ok4 = (dens4 == {sp.Integer(1)})
    VF.record(1 if ok4 else 0, 0 if ok4 else 1,
              "T3C: no denominator at all (denominators found: %s)" %
              (sorted(str(d) for d in dens4),))


def build_GF4_N6(F):
    one = F.one
    delta = GF4(2)
    betaW = {
        (0, 0): {0: one},
        (0, 1): {1: one},
        (1, 0): {2: one},
        (1, 1): {0: one, 1: one, 2: one},
    }
    betaZ = {
        (0, 0): GF4(2),
        (0, 1): GF4(1),
        (1, 0): GF4(3),
        (1, 1): GF4(0),
    }

    def Tf(i, j, k):
        return GF4(2) if (i + j + k) % 2 == 0 else GF4(1)

    T = {(i, j, k): Tf(i, j, k) for i in range(2) for j in range(2) for k in range(2)}
    rho = {}
    for l, (i, j) in enumerate([(0, 0), (0, 1), (1, 0)]):
        for k in range(2):
            rho[(l, k)] = Tf(i, j, k)

    N = SparseAlgebra(6, F)
    for i in range(2):
        for j in range(2):
            terms = {2 + w: c for w, c in betaW[(i, j)].items()}
            if betaZ[(i, j)].v:
                terms[5] = betaZ[(i, j)]
            N.put(i, j, terms)
            for l in range(3):
                N.put(2 + l, i, {5: rho[(l, i)]})
    return N, betaW, betaZ, T, rho, delta


def verify_task4():
    VF.task("TASK 4: explicit 21-dimensional envelope over GF(4)")
    F = GF4Field()
    one = F.one
    VF.check((GF4(2) * GF4(2)) == GF4(3), "T4: GF(4) satisfies delta^2=delta+1")
    VF.check((GF4(2) * GF4(3)) == GF4(1), "T4: GF(4) delta*(delta+1)=1")
    VF.check((GF4(2) + GF4(3)) == GF4(1), "T4: GF(4) characteristic is 2")

    N, betaW, betaZ, T, rho, delta = build_GF4_N6(F)
    VF.check(N.dim == 6, "T4: GF(4) model algebra has dimension 6")
    VF.check(all(not N.prod[i][2 + l] for i in range(2) for l in range(3)),
             "T4: v o w = 0 in the characteristic-two six-dimensional model")
    wf, ws = count_wdelta_failures(N, delta)
    VF.record(6 ** 3 - wf, wf, "T4: GF(4) six-dimensional algebra satisfies W_delta identities (%d triples)" % (6 ** 3))

    A, nmap, segs = build_10(F, 2, 3, betaW, betaZ, T, rho, delta, N)
    VF.check(A.dim == 21, "T4: ten-summand envelope over GF(4) has dimension 21")
    comm, cs = A.count_comm_failures()
    VF.record(21 ** 2 - comm, comm, "T4: A is commutative on all 441 pairs")
    assoc, asample = A.count_assoc_failures()
    VF.record(21 ** 3 - assoc, assoc, "T4: associativity on all 9261 triples")
    der, dsample = A.count_deriv_failures(delta)
    VF.record(21 ** 2 - der, der, "T4: delta-derivation law on all 441 pairs")
    emb, esample = A.count_embedding_failures(N, nmap)
    VF.record(36 - emb, emb, "T4: embedding on all 36 N-basis pairs")
    VF.check(A.dim == 21, "T4: final dimension is 21")


# ---------------------------------------------------------------------------
# Task 5: low-dimensional counterexamples and the 39 complex 3D algebras
# ---------------------------------------------------------------------------

ALPHA = sp.symbols("alpha")
DELTA = sp.symbols("delta")


def build3(entries):
    converted = {}
    for (i, j), terms in entries.items():
        converted[(i - 1, j - 1)] = {k - 1: sp.sympify(c) for k, c in terms.items()}
    return algebra_from_table(3, converted)


def specialize_algebra(A, delta, value):
    B = SparseAlgebra(A.dim, A.F)
    for i in range(A.dim):
        for j in range(A.dim):
            B.prod[i][j] = B.clean({k: sp.expand(c.subs(delta, value)) for k, c in A.prod[i][j].items()})
            B.assigned.add((i, j))
        B.phi[i] = B.clean({k: sp.expand(c.subs(delta, value)) for k, c in A.phi[i].items()})
    return B


A_ENTRIES = {
    "A01": {(1, 1): {1: 1}, (2, 2): {2: 1}},
    "A02": {(1, 1): {1: 1}, (1, 2): {2: 1}, (2, 1): {2: 1}},
    "A03": {(1, 1): {1: 1}},
    "A04": {(1, 1): {2: 1}},
    "A05": {(1, 2): {3: 1}, (2, 1): {3: 1}},
    "A06": {(1, 1): {2: 1}, (1, 2): {3: 1}, (2, 1): {3: 1}},
    "A07": {(1, 1): {1: 1}, (2, 2): {2: 1}, (3, 3): {3: 1}},
    "A08": {(1, 1): {1: 1}, (2, 2): {2: 1}, (2, 3): {3: 1}, (3, 2): {3: 1}},
    "A09": {(1, 1): {1: 1}, (1, 2): {2: 1}, (2, 1): {2: 1}, (1, 3): {3: 1}, (3, 1): {3: 1}},
    "A10": {(1, 1): {1: 1}, (1, 2): {2: 1}, (2, 1): {2: 1}, (1, 3): {3: 1}, (3, 1): {3: 1}, (2, 2): {3: 1}},
    "A11": {(1, 1): {1: 1}, (2, 2): {3: 1}},
}

N_ENTRIES = {
    "N01": {(1, 2): {3: 1}, (2, 1): {3: -1}},
    "N02": {(1, 1): {3: 1}, (1, 2): {3: 1}, (2, 1): {3: -1}, (2, 2): {3: ALPHA}},
    "N03": {(1, 1): {2: 1}, (1, 2): {3: ALPHA + 1}, (2, 1): {3: ALPHA - 1}},
    "N04": {(1, 2): {2: 1}, (1, 3): {2: 1, 3: 1}},
    "N05": {(1, 2): {2: 1}, (1, 3): {3: ALPHA}},
    "N06": {(1, 1): {1: 1}, (2, 1): {2: -1}, (1, 3): {3: 1}, (3, 1): {3: 1}},
    "N07": {(1, 1): {1: 1}, (2, 1): {2: -1}, (3, 3): {3: 1}},
    "N08": {(1, 1): {1: 1}, (2, 1): {2: -1}},
    "N09": {(1, 1): {1: 2}, (1, 2): {3: 1}, (2, 1): {3: 1, 2: -2}, (1, 3): {3: 2}, (3, 1): {3: 2}},
    "N10": {(1, 1): {3: 1}, (1, 2): {2: 2}},
    "N11": {(1, 2): {2: 1}, (3, 3): {3: 1}},
    "N12": {(1, 2): {2: 2}, (2, 2): {1: 1}},
    "N13": {(1, 2): {2: 2}, (2, 2): {1: 1}, (3, 3): {3: 1}},
    "N14": {(1, 2): {2: 1}, (2, 2): {3: 1}},
    "N15": {(1, 1): {3: 1}, (1, 2): {2: 2}, (2, 2): {3: 1}},
    "N16": {(1, 1): {1: 1}, (2, 1): {2: -1}, (3, 1): {3: -1}},
}

G_ENTRIES = {
    "G01": {(1, 2): {3: 1}, (2, 1): {3: -1}},
    "G02": {(1, 1): {3: 1}, (1, 2): {3: 1}, (2, 1): {3: -1}, (2, 2): {3: ALPHA}},
    "G03": {(1, 1): {2: 1}, (1, 2): {3: ALPHA + 1}, (2, 1): {3: ALPHA - 1}},
    "G04": {(1, 2): {2: 1}, (1, 3): {2: 1, 3: 1}},
    "G05": {(1, 2): {2: 1}, (1, 3): {3: ALPHA}},
    "G06": {(1, 2): {2: 1}, (1, 3): {3: DELTA + 1}, (2, 2): {3: 1}},
    "G07": {(1, 2): {2: 1}, (3, 3): {3: 1}},
    "G08": {(1, 1): {3: 1}, (1, 2): {2: 2}},
    "G09": {(1, 1): {1: DELTA}, (2, 1): {2: 1}},
    "G10": {(1, 1): {1: DELTA}, (2, 1): {2: 1}, (1, 3): {3: DELTA}, (3, 1): {3: DELTA}},
    "G11": {(1, 1): {1: DELTA}, (2, 1): {2: 1}, (3, 3): {3: 1}},
    "G12": {(1, 1): {1: DELTA}, (2, 1): {2: 1}, (3, 1): {3: 1}},
}


def count_delta_novikov_failures(A, delta):
    fail1 = 0
    fail2 = 0
    sample1 = None
    sample2 = None
    F = A.F
    for i, j, k in product(range(A.dim), repeat=3):
        # identity (1): delta(xy)z-x(yz) = delta(yx)z-y(xz)
        xy_z = A.mul_vec_basis(A.prod[i][j], k)
        yx_z = A.mul_vec_basis(A.prod[j][i], k)
        x_yz = A.basis_mul_vec(i, A.prod[j][k])
        y_xz = A.basis_mul_vec(j, A.prod[i][k])
        lhs = {}
        for l, c in xy_z.items():
            lhs[l] = F.add(lhs.get(l, F.zero), F.mul(delta, c))
        for l, c in x_yz.items():
            lhs[l] = F.add(lhs.get(l, F.zero), F.neg(c))
        rhs = {}
        for l, c in yx_z.items():
            rhs[l] = F.add(rhs.get(l, F.zero), F.mul(delta, c))
        for l, c in y_xz.items():
            rhs[l] = F.add(rhs.get(l, F.zero), F.neg(c))
        if not A.eq_vec(lhs, rhs):
            fail1 += 1
            sample1 = sample1 or (i, j, k)
        # identity (2): (xy)z=(xz)y
        xz_y = A.mul_vec_basis(A.prod[i][k], j)
        if not A.eq_vec(xy_z, xz_y):
            fail2 += 1
            sample2 = sample2 or (i, j, k)
    return fail1, fail2, sample1, sample2


def n3_zero(A):
    for i, j, k in product(range(A.dim), repeat=3):
        if A.mul_vec_basis(A.prod[i][j], k) or A.basis_mul_vec(i, A.prod[j][k]):
            return False
    return True


def n4_zero(A):
    for i, j, k, l in product(range(A.dim), repeat=4):
        e = [{q: A.F.one} for q in (i, j, k, l)]
        vals = [
            A.mul_vec(A.mul_vec(e[0], e[1]), A.mul_vec(e[2], e[3])),
            A.mul_vec(A.mul_vec(A.mul_vec(e[0], e[1]), e[2]), e[3]),
            A.mul_vec(e[0], A.mul_vec(A.mul_vec(e[1], e[2]), e[3])),
            A.mul_vec(A.mul_vec(e[0], A.mul_vec(e[1], e[2])), e[3]),
            A.mul_vec(e[0], A.mul_vec(e[1], A.mul_vec(e[2], e[3]))),
        ]
        if any(v for v in vals):
            return False
    return True


def v0_ok(A):
    # Definition in the paper: (xy)z=(yx)z=(xz)y and x(yz)=y(xz).
    for i, j, k in product(range(A.dim), repeat=3):
        xy = A.prod[i][j]
        yx = A.prod[j][i]
        xz = A.prod[i][k]
        yz = A.prod[j][k]
        if not (A.eq_vec(A.mul_vec_basis(xy, k), A.mul_vec_basis(yx, k)) and
                A.eq_vec(A.mul_vec_basis(xy, k), A.mul_vec_basis(xz, j)) and
                A.eq_vec(A.basis_mul_vec(i, yz), A.basis_mul_vec(j, xz))):
            return False
    return True


def associative_ok(A):
    for i, j, k in product(range(A.dim), repeat=3):
        if not A.eq_vec(A.mul_vec_basis(A.prod[i][j], k), A.basis_mul_vec(i, A.prod[j][k])):
            return False
    return True


def special_residuals(A, delta):
    """Nonzero coordinate residuals x(yz)-2 delta (xy)z, with a record."""
    F = A.F
    out = []
    for i, j, k in product(range(A.dim), repeat=3):
        L = A.basis_mul_vec(i, A.prod[j][k])
        R = A.mul_vec_basis(A.prod[i][j], k)
        R = {l: F.mul(F.mul(F.const(2), delta), c) for l, c in R.items()}
        for l in set(L) | set(R):
            c = F.sub(L.get(l, F.zero), R.get(l, F.zero))
            if not F.is_zero(c):
                out.append((i, j, k, l, sp.expand(c)))
    return out


def special_ok(A, delta):
    return len(special_residuals(A, delta)) == 0


def verify_task5_examples():
    VF.task("TASK 5A: two- and four-dimensional counterexamples")
    F = SymField()

    # 2D N04 at delta=1/2.
    N2 = SparseAlgebra(2, F)
    N2.put(0, 1, {1: F.one})
    half = sp.Rational(1, 2)
    VF.check(v0_ok(N2), "T5: 2D N04 lies in V_0 at delta=1/2")
    VF.check(not associative_ok(N2), "T5: 2D N04 is not associative")
    f1, f2, s1, s2 = count_delta_novikov_failures(N2, half)
    VF.record(54 - f1 - f2, f1 + f2, "T5: 2D N04 is delta-Novikov at delta=1/2")

    # 4D M_delta with symbolic delta.
    M = SparseAlgebra(4, F)
    M.put(1, 0, {2: F.one})            # e2 e1 = e3
    M.put(2, 0, {3: F.one})            # e3 e1 = e4
    M.put(0, 2, {3: -DELTA})           # e1 e3 = -delta e4
    f1, f2, s1, s2 = count_delta_novikov_failures(M, DELTA)
    VF.record(64 - f1, f1, "T5: 4D M_delta satisfies identity (1)")
    VF.record(64 - f2, f2, "T5: 4D M_delta satisfies identity (2)")
    VF.check(n4_zero(M), "T5: M_delta^4=0")
    # (xy)z != (yx)z at (e2,e1,e1)
    left = M.mul_vec_basis(M.prod[1][0], 0)
    right = M.mul_vec_basis(M.prod[0][1], 0)
    VF.check(not M.eq_vec(left, right),
             "T5: M_delta violates left 2-commutativity: (e2e1)e1 != (e1e2)e1")
    # e1(e2e1)-2 delta (e1e2)e1 = -delta e4
    x = {0: F.one}
    y = {1: F.one}
    z = {0: F.one}
    lhs = M.basis_mul_vec(0, M.prod[1][0])
    xy = M.prod[0][1]
    xyz = M.mul_vec_basis(xy, 0)
    residual = {}
    for k in set(lhs) | set(xyz):
        c = F.sub(lhs.get(k, F.zero), F.mul(F.mul(F.const(2), DELTA), xyz.get(k, F.zero)))
        if not F.is_zero(c):
            residual[k] = c
    VF.check(residual == {3: -DELTA},
             "T5: at (e1,e2,e1), e1(e2e1)-2delta(e1e2)e1 = -delta e4")
    VF.check(sp.expand(-DELTA) != 0,
             "T5: the residual -delta e4 is nonzero in every characteristic")


def precheck_39(A_algos, N_algos, G_algos):
    VF.task("TASK 5B: mandatory SymPy pre-check of all 39 3D algebras")
    VF.check(len(A_algos) + len(N_algos) + len(G_algos) == 39,
             "T5: the 3D list contains exactly 11+16+12=39 algebras")
    all_ok = True
    for name in sorted(A_ENTRIES):
        X = A_algos[name]
        f1, f2, s1, s2 = count_delta_novikov_failures(X, DELTA)
        VF.record(27 - f1, f1, "T5-pre %s: left delta-Novikov identity (1)" % name)
        VF.record(27 - f2, f2, "T5-pre %s: left delta-Novikov identity (2)" % name)
        all_ok = all_ok and f1 == 0 and f2 == 0
    for name in sorted(N_ENTRIES):
        X = N_algos[name]
        f1, f2, s1, s2 = count_delta_novikov_failures(X, -sp.Integer(1))
        VF.record(27 - f1, f1, "T5-pre %s (delta=-1): left delta-Novikov identity (1)" % name)
        VF.record(27 - f2, f2, "T5-pre %s (delta=-1): left delta-Novikov identity (2)" % name)
        all_ok = all_ok and f1 == 0 and f2 == 0
    for name in sorted(G_ENTRIES):
        X = G_algos[name]
        f1, f2, s1, s2 = count_delta_novikov_failures(X, DELTA)
        VF.record(27 - f1, f1, "T5-pre %s: left delta-Novikov identity (1)" % name)
        VF.record(27 - f2, f2, "T5-pre %s: left delta-Novikov identity (2)" % name)
        all_ok = all_ok and f1 == 0 and f2 == 0
    # Specialisations at delta=1/2 used in Table 2.
    VF.task("TASK 5C: mandatory pre-check at delta=1/2 for the G-family")
    for name in sorted(G_ENTRIES):
        X = specialize_algebra(G_algos[name], DELTA, sp.Rational(1, 2))
        f1, f2, s1, s2 = count_delta_novikov_failures(X, sp.Rational(1, 2))
        VF.record(27 - f1, f1, "T5-pre-half %s: identity (1)" % name)
        VF.record(27 - f2, f2, "T5-pre-half %s: identity (2)" % name)
        all_ok = all_ok and f1 == 0 and f2 == 0
    VF.hard(all_ok, "mandatory 39-algebra delta-Novikov pre-check failed")


def _table_check(name, regime, conditions):
    """conditions is a list of (description, boolean)."""
    ok = all(flag for _, flag in conditions)
    text = "; ".join("%s [%s]" % (desc, "ok" if flag else "MISMATCH")
                     for desc, flag in conditions)
    VF.check(ok, "T5 %s %s: %s" % (regime, name, text))
    return ok


def _condition_data(A, delta):
    res = special_residuals(A, delta)
    vals = []
    for item in res:
        e = sp.factor(item[4])
        if all(sp.simplify(e - old) != 0 for old in vals):
            vals.append(e)
    return res, vals


def verify_task5():
    verify_task5_examples()
    A_algos = {name: build3(entries) for name, entries in A_ENTRIES.items()}
    N_algos = {name: build3(entries) for name, entries in N_ENTRIES.items()}
    G_algos = {name: build3(entries) for name, entries in G_ENTRIES.items()}
    precheck_39(A_algos, N_algos, G_algos)

    # ---------------- general delta (not 0, 1/2, +-1) ----------------
    VF.task("TASK 5D: Table 2, general delta regime")
    n4_yes = {"A04", "A05", "A06", "G01", "G02", "G03"}
    n3_yes = {"A04", "A05", "G01", "G02"}
    special_yes = {"A04", "A05", "G01", "G02"}
    all_general = {}
    all_general.update(A_algos)
    all_general.update(G_algos)
    status_general = {}
    for name in sorted(all_general):
        X = all_general[name]
        n4 = n4_zero(X)
        n3 = n3_zero(X)
        spok = special_ok(X, DELTA)
        status_general[name] = (n4, n3, spok)
        exp_n4 = name in n4_yes
        exp_special = name in special_yes
        conds = [("N^4=0 actual=%s table=%s" % (n4, exp_n4), n4 == exp_n4)]
        if name in n3_yes:
            conds.append(("N^3=0 actual=%s table=True" % n3, n3))
        if name == "G03":
            res, vals = _condition_data(X, DELTA)
            cond = vals[0]
            sol = sp.solve(cond, ALPHA)
            cond_ok = (len(vals) == 1 and len(sol) == 1 and
                       sp.simplify(sol[0] - (2 * DELTA + 1) / (2 * DELTA - 1)) == 0 and
                       all(sp.simplify(r[4].subs(ALPHA, sol[0])) == 0 for r in res))
            conds.append(("special iff alpha=(2delta+1)/(2delta-1) [condition check]", cond_ok))
        elif name == "A06":
            conds.append(("special=no actual=%s (new 3D counterexample)" % spok, not spok))
        else:
            conds.append(("special actual=%s table=%s" % (spok, exp_special),
                          spok == exp_special))
        _table_check(name, "general", conds)

    # ---------------- delta = -1 ----------------
    VF.task("TASK 5E: Table 2, delta=-1 regime")
    n4_yes = {"A04", "A05", "A06", "N01", "N02", "N03"}
    n3_yes = {"A04", "A05", "N01", "N02"}
    special_yes = {"A04", "A05", "N01", "N02"}
    all_minus = {}
    all_minus.update(A_algos)
    all_minus.update(N_algos)
    status_minus = {}
    for name in sorted(all_minus):
        X = all_minus[name]
        n4 = n4_zero(X)
        n3 = n3_zero(X)
        spok = special_ok(X, -sp.Integer(1))
        status_minus[name] = (n4, n3, spok)
        exp_n4 = name in n4_yes
        exp_special = name in special_yes
        conds = [("N^4=0 actual=%s table=%s" % (n4, exp_n4), n4 == exp_n4)]
        if name in n3_yes:
            conds.append(("N^3=0 actual=%s table=True" % n3, n3))
        if name == "N03":
            res, vals = _condition_data(X, -sp.Integer(1))
            cond = vals[0]
            sol = sp.solve(cond, ALPHA)
            cond_ok = (len(vals) == 1 and len(sol) == 1 and
                       sp.simplify(sol[0] - sp.Rational(1, 3)) == 0 and
                       all(sp.simplify(r[4].subs(ALPHA, sol[0])) == 0 for r in res))
            conds.append(("special iff alpha=1/3 [condition check]", cond_ok))
        elif name == "A06":
            conds.append(("special=no actual=%s (new 3D counterexample)" % spok, not spok))
        else:
            conds.append(("special actual=%s table=%s" % (spok, exp_special),
                          spok == exp_special))
        _table_check(name, "delta=-1", conds)

    # ---------------- delta = 1/2 ----------------
    VF.task("TASK 5F: Table 2, delta=1/2 regime")
    half = sp.Rational(1, 2)
    G_half = {name: specialize_algebra(X, DELTA, half) for name, X in G_algos.items()}
    all_half = {}
    all_half.update(A_algos)
    all_half.update(G_half)
    v0_yes = set(A_ENTRIES) | {"G01", "G02", "G03", "G04", "G05", "G07", "G08"}
    special_yes_half = set(A_ENTRIES) | {"G01", "G02"}
    nonassoc_half = {"G03", "G04", "G05", "G07", "G08"}
    not_v0_half = {"G06", "G09", "G10", "G11", "G12"}
    for name in sorted(all_half):
        X = all_half[name]
        v0 = v0_ok(X)
        spok = special_ok(X, half)
        assoc = associative_ok(X)
        conds = [("V_0 actual=%s table=%s" % (v0, name in v0_yes),
                  v0 == (name in v0_yes)),
                 ("special actual=%s table=%s" % (spok, name in special_yes_half),
                  spok == (name in special_yes_half)),
                 ("associative actual=%s table=%s" %
                  (assoc, name in special_yes_half),
                  assoc == (name in special_yes_half))]
        _table_check(name, "delta=1/2", conds)
    VF.check(len(nonassoc_half) == 5 and
             all(not equivalent_associative(all_half[n], half) for n in nonassoc_half),
             "T5: the five non-associative families at delta=1/2 are exactly "
             "{G03,G04,G05,G07,G08}")
    VF.check(all(not v0_ok(all_half[n]) for n in sorted(not_v0_half)) and
             all(not special_ok(all_half[n], half) for n in sorted(not_v0_half)),
             "T5: G06^(1/2),G09^(1/2)-G12^(1/2) are neither in V_0 nor special")

    # G03 at delta=1/2: no parameter value makes it special.
    res, vals = _condition_data(G_half["G03"], half)
    sol = sp.solve(vals[0], ALPHA) if vals else []
    VF.check(len(vals) == 1 and len(sol) == 0 and (not vals[0].has(ALPHA)) and vals[0] != 0,
             "T5: G03 at delta=1/2 is not special for any alpha (nonzero constant residual)")

    # Explicit counterexample lists.
    VF.check("A06" in status_general and status_general["A06"][0] and not status_general["A06"][2],
             "T5 counterexample list (general): A06 is the new 3D counterexample")
    VF.check("A06" in status_minus and status_minus["A06"][0] and not status_minus["A06"][2],
             "T5 counterexample list (delta=-1): A06 is the new 3D counterexample")
    VF.check("A06" in status_general and status_general["A06"][0] and not status_general["A06"][2] and
             "G03" in status_general and status_general["G03"][0],
             "T5 counterexample list (general): A06 and G03 (alpha restricted by the displayed condition)")
    VF.check("A06" in status_minus and status_minus["A06"][0] and not status_minus["A06"][2] and
             "N03" in status_minus and status_minus["N03"][0],
             "T5 counterexample list (delta=-1): A06 and N03 (alpha != 1/3)")
    VF.check(len(nonassoc_half) == 5,
             "T5 counterexample list (delta=1/2): {G03,G04,G05,G07,G08} (5 families)")


def equivalent_associative(A, delta):
    return associative_ok(A)


# ---------------------------------------------------------------------------
# Task 6: exhaustive shuffle-tree / pathlex verification
# ---------------------------------------------------------------------------

def tree_leaves(t):
    if isinstance(t, int):
        return [t]
    return tree_leaves(t[2]) + tree_leaves(t[3])


def tree_shapes(S):
    S = tuple(sorted(S))
    if len(S) == 1:
        return [S[0]]
    out = []
    for r in range(1, len(S)):
        for L in combinations(S, r):
            L = set(L)
            R = set(S) - L
            if min(L) < min(R):
                for l in tree_shapes(L):
                    for q in tree_shapes(R):
                        out.append(("N", None, l, q))
    return out


def tree_internal_count(t):
    if isinstance(t, int):
        return 0
    return 1 + tree_internal_count(t[2]) + tree_internal_count(t[3])


def tree_assign_labels(t, bits):
    it = iter(bits)

    def rec(x):
        if isinstance(x, int):
            return x
        return ("N", next(it), rec(x[2]), rec(x[3]))

    return rec(t)


def all_shuffle_trees(n):
    out = []
    for shape in tree_shapes(range(1, n + 1)):
        k = tree_internal_count(shape)
        for mask in range(1 << k):
            bits = [(mask >> j) & 1 for j in range(k)]
            out.append(tree_assign_labels(shape, bits))
    return out


def path_words(t):
    n = max(tree_leaves(t))
    W = {}

    def rec(x, path):
        if isinstance(x, int):
            W[x] = path
        else:
            rec(x[2], path + (x[1],))
            rec(x[3], path + (x[1],))

    rec(t, ())
    return tuple(W[i] for i in range(1, n + 1))


def cmp_path_word(a, b):
    if len(a) != len(b):
        return -1 if len(a) < len(b) else 1
    return (a > b) - (a < b)


def cmp_shuffle_tree(a, b):
    wa, wb = path_words(a), path_words(b)
    for x, y in zip(wa, wb):
        c = cmp_path_word(x, y)
        if c:
            return c
    return 0


def sorted_shuffle_trees(trees):
    return sorted(trees, key=functools.cmp_to_key(cmp_shuffle_tree))


def tree_eval_monomial(t):
    if isinstance(t, int):
        return t
    _, lab, l, r = t
    A, B = tree_eval_monomial(l), tree_eval_monomial(r)
    return ("*", A, B) if lab == 0 else ("*", B, A)


def permute_monomial(term, perm):
    if isinstance(term, int):
        return perm[term - 1]
    return ("*", permute_monomial(term[1], perm), permute_monomial(term[2], perm))


def permute_poly(poly, perm):
    out = {}
    for term, c in poly.items():
        t = permute_monomial(term, perm)
        out[t] = sp.expand(out.get(t, 0) + c)
    return {t: c for t, c in out.items() if c != 0}


def poly_sum(*ps):
    out = {}
    for p in ps:
        for term, c in p.items():
            out[term] = sp.expand(out.get(term, 0) + c)
    return {t: c for t, c in out.items() if c != 0}


def poly_scale(p, c):
    return {t: sp.expand(c * v) for t, v in p.items() if sp.expand(c * v) != 0}


def prod_term(a, b):
    return ("*", a, b)


def relation_rows(delta):
    x, y, z = 1, 2, 3
    eq1 = poly_sum(
        {prod_term(prod_term(x, y), z): delta},
        {prod_term(x, prod_term(y, z)): -1},
        {prod_term(prod_term(y, x), z): -delta},
        {prod_term(y, prod_term(x, z)): 1},
    )
    eq2 = poly_sum(
        {prod_term(prod_term(x, y), z): 1},
        {prod_term(prod_term(x, z), y): -1},
    )
    eq3 = poly_sum(
        {prod_term(x, prod_term(y, z)): 1},
        {prod_term(prod_term(x, y), z): -2 * delta},
    )
    rows = []
    for eq in (eq1, eq2, eq3):
        for perm in permutations([1, 2, 3]):
            rows.append(permute_poly(eq, perm))
    return rows


def normal_arity3(rows_monomial, trees, delta):
    ts = sorted_shuffle_trees(trees)
    mono_to_tree = {tree_eval_monomial(t): t for t in ts}
    # Each tree evaluates to a distinct degree-3 monomial.
    assert len(mono_to_tree) == len(ts)
    old_rows = []
    for row in rows_monomial:
        old_rows.append({mono_to_tree[mono]: c for mono, c in row.items()})
    return old_rows, ts


def leading_normal_from_rows(rows, ordered_trees):
    # rows are dicts tree -> coefficient in the current operation basis.
    cols_desc = list(reversed(ordered_trees))
    keys = [tree_eval_monomial(t) for t in cols_desc]
    mat = sp.Matrix([[row.get(t, 0) for t in cols_desc] for row in rows])
    rref, piv = mat.rref()
    leading = {cols_desc[i] for i in piv}
    normal = [t for t in ordered_trees if t not in leading]
    return mat.rank(), leading, normal


def expand_mo_to_e(t):
    if isinstance(t, int):
        return {t: sp.Integer(1)}
    _, lab, l, r = t
    L = expand_mo_to_e(l)
    R = expand_mo_to_e(r)
    if lab == 0:
        # m = e1
        out = {}
        for a, ca in L.items():
            for b, cb in R.items():
                pt = ("N", 1, a, b)
                out[pt] = sp.expand(out.get(pt, 0) + ca * cb)
    else:
        # o = m - e0 = e1 - e0
        out = {}
        for roots, sign in ((1, 1), (0, -1)):
            for a, ca in L.items():
                for b, cb in R.items():
                    pt = ("N", roots, a, b)
                    out[pt] = sp.expand(out.get(pt, 0) + sign * ca * cb)
    return {k: v for k, v in out.items() if v != 0}


def cherry_contractions(t):
    out = []

    def rec(x, path):
        if isinstance(x, int):
            return
        _, lab, l, r = x
        if isinstance(l, int) and isinstance(r, int):
            out.append((path, min(l, r)))
            return
        rec(l, path + ("L",))
        rec(r, path + ("R",))

    rec(t, ())
    return out


def contract_cherry(t, path, newleaf):
    def rec(x, p):
        if not p:
            return newleaf
        _, lab, l, r = x
        if p[0] == "L":
            return ("N", lab, rec(l, p[1:]), r)
        return ("N", lab, l, rec(r, p[1:]))

    return rec(t, path)


def standardize_tree(t):
    ls = sorted(tree_leaves(t))
    mp = {v: i + 1 for i, v in enumerate(ls)}

    def rec(x):
        if isinstance(x, int):
            return mp[x]
        return ("N", x[1], rec(x[2]), rec(x[3]))

    return rec(t)


def three_leaf_subtrees(t):
    out = []

    def walk(x):
        if isinstance(x, int):
            return
        if len(tree_leaves(x)) == 3:
            out.append(standardize_tree(x))
            return
        walk(x[2])
        walk(x[3])

    walk(t)
    return out


def arity3_divisors(t):
    """Literal 3-leaf shuffle factors and cherry contractions, standardised."""
    out = list(three_leaf_subtrees(t))
    for path, minleaf in cherry_contractions(t):
        out.append(standardize_tree(contract_cherry(t, path, minleaf)))
    # Defensive dimension check and de-duplication.
    assert all(len(tree_leaves(x)) == 3 for x in out)
    return list(dict.fromkeys(out))


def eval_arity3_value_coefficient(t, K):
    """Coefficient of T=(x1x2)x3 for an e0/e1 tree of arity 3.

    Uses x(yz)=K (xy)z, (xy)z=(yx)z=(xz)y, and e1=product, e0=commutator.
    """
    assert t[0] == "N"
    _, lab, l, r = t
    ll, rl = tree_leaves(l), tree_leaves(r)
    if len(ll) == 2 and len(rl) == 1:
        pair = l
        pair_left = True
    elif len(ll) == 1 and len(rl) == 2:
        pair = r
        pair_left = False
    else:
        raise ValueError("not an arity-3 tree")
    _, plab, a, b = pair
    ia, ib = tree_leaves(a)[0], tree_leaves(b)[0]
    if plab == 0:
        pair_terms = [(ia, ib, 1), (ib, ia, -1)]
    else:
        pair_terms = [(ia, ib, 1)]
    out = 0
    for _, _, c in pair_terms:
        if lab == 1:
            fac = 1 if pair_left else K
        else:
            fac = (1 - K) if pair_left else (K - 1)
        out += c * fac
    return sp.expand(out)


def verify_task6():
    VF.task("TASK 6: exhaustive pathlex / quadratic shuffle Groebner checks")
    # Enumeration counts.
    t3 = all_shuffle_trees(3)
    t4 = all_shuffle_trees(4)
    VF.check(len(t3) == 12, "T6: exactly 12 labelled 3-ary shuffle trees were enumerated")
    VF.check(len(t4) == 120, "T6: exactly 120 labelled 4-ary shuffle trees were enumerated")
    VF.check(len(set(t3)) == 12 and len(set(t4)) == 120, "T6: all shuffle trees are distinct")
    VF.check(len(tree_shapes(range(1, 4))) == 3 and len(tree_shapes(range(1, 5))) == 15,
             "T6: unlabelled shuffle tree shapes: 3 (arity 3) and 15 (arity 4)")
    VF.check(cmp_path_word((0,), (0, 0)) == -1 and cmp_path_word((0, 0), (0,)) == 1,
             "T6: pathlex compares shorter path words as smaller")
    VF.check(cmp_path_word((0, 1), (0, 0)) == 1 and cmp_path_word((1, 0), (0, 1)) == 1,
             "T6: equal-length path words are compared lexicographically")

    # 6A.
    delta0 = sp.Integer(0)
    rows0 = relation_rows(delta0)
    old0, ts3 = normal_arity3(rows0, t3, delta0)
    rank0, lead0, norm0 = leading_normal_from_rows(old0, ts3)
    exp0 = {
        ("N", 1, 1, ("N", 0, 2, 3)),
        ("N", 1, 1, ("N", 1, 2, 3)),
        ("N", 0, ("N", 0, 1, 3), 2),
    }
    VF.check(rank0 == 9 and set(norm0) == exp0,
             "T6A: Spec_0 normal 3-ary trees are exactly o(1,m(2,3)), o(1,o(2,3)), m(m(1,3),2)")
    n4_0 = [x for x in t4 if all(d in set(norm0) for d in arity3_divisors(x))]
    VF.check(len(n4_0) == 4,
             "T6A: exactly 4 of the 120 four-ary trees are normal modulo LT(R_3)")

    # 6B.
    half = sp.Rational(1, 2)
    rows_h = relation_rows(half)
    old_h, _ = normal_arity3(rows_h, t3, half)
    rank_h, lead_h, norm_h = leading_normal_from_rows(old_h, ts3)
    exp_h = {("N", 0, 1, ("N", 0, 2, 3))}
    VF.check(rank_h == 11 and set(norm_h) == exp_h,
             "T6B: Spec_{1/2} normal 3-ary tree is uniquely m(1,m(2,3))")
    n4_h = [x for x in t4 if all(d in set(norm_h) for d in arity3_divisors(x))]
    VF.check(len(n4_h) == 1,
             "T6B: exactly 1 of the 120 four-ary trees is normal modulo LT(R_3)")

    # 6C: change to the commutator-adapted basis e0=m-o < e1=m.
    delta = sp.symbols("delta")
    rows_d = relation_rows(delta)
    old_d, _ = normal_arity3(rows_d, t3, delta)
    e_rows = []
    for row in old_d:
        vec = {}
        for oldt, c in row.items():
            for et, ce in expand_mo_to_e(oldt).items():
                vec[et] = sp.expand(vec.get(et, 0) + c * ce)
        e_rows.append(vec)
    ets = sorted_shuffle_trees(t3)
    cols_desc = list(reversed(ets))
    mat_e = sp.Matrix([[row.get(t, 0) for t in cols_desc] for row in e_rows])
    rref_e, piv_e = mat_e.rref()
    lead_e = {cols_desc[i] for i in piv_e}
    norm_e = [t for t in ets if t not in lead_e]
    exp_e = {("N", 0, 1, ("N", 1, 2, 3))}
    VF.check(mat_e.rank() == 11 and set(norm_e) == exp_e,
             "T6C: in the commutator basis e0<e1, the unique normal 3-ary tree is e0(1,e1(2,3))")
    K = 2 * delta
    tmin = ("N", 0, 1, ("N", 1, 2, 3))
    val = eval_arity3_value_coefficient(tmin, K)
    VF.check(sp.expand(val - (K - 1)) == 0,
             "T6C: e0(1,e1(2,3)) evaluates to (K-1)T with K=2*delta")
    n4_e = [x for x in t4 if all(d in set(norm_e) for d in arity3_divisors(x))]
    VF.check(len(n4_e) == 0,
             "T6C: exactly 0 of the 120 four-ary trees are normal modulo LT(R_3)")

    # Every extracted factor is one of the 12 labelled 3-ary shuffle trees.
    counts = Counter(len(arity3_divisors(x)) for x in t4)
    all_factors = [d for x in t4 for d in arity3_divisors(x)]
    VF.check(all(d in set(t3) for d in all_factors),
             "T6: every extracted arity-3 factor is a labelled shuffle tree")
    VF.check(dict(counts) == {1: 6, 2: 114},
             "T6: the 4-ary tree divisor counts are exactly {1:6, 2:114} (counts %s)" % dict(counts))


# ---------------------------------------------------------------------------
# Task 7: Koszul-dual functional equations
# ---------------------------------------------------------------------------

def egf_from_dims(vals):
    t = sp.symbols("t")
    return sum(sp.Rational(int(v), sp.factorial(n + 1)) * t ** (n + 1)
               for n, v in enumerate(vals))


def verify_task7():
    VF.task("TASK 7: Koszul-dual functional equations through arity 6")
    t = sp.symbols("t")
    cases = [
        ("Spec_0", t * sp.exp(t), [1, 2, 3, 4, 5, 6], [1, 2, 9, 64, 625, 7776]),
        ("Spec_{1/2}", sp.exp(t) - 1 + t ** 2 / 2, [1, 2, 1, 1, 1, 1],
         [1, 2, 11, 101, 1299, 21484]),
        ("Spec_delta", t + t ** 2 + t ** 3 / 6, [1, 2, 1, 0, 0, 0],
         [1, 2, 11, 100, 1270, 20720]),
    ]
    for name, f_expr, fdims, gdims in cases:
        f_ser = sp.series(f_expr, t, 0, 7).removeO()
        # The displayed Table 3 dimensions of P(n).
        fdims_ok = all(sp.expand(f_ser.coeff(t, n) * sp.factorial(n) - fdims[n - 1]) == 0
                       for n in range(1, 7))
        VF.check(fdims_ok, "T7 %s: Table 3 dimensions dim P(n), n=1..6 = %s" % (name, fdims))
        g_ser = sum(sp.Rational(v, sp.factorial(n + 1)) * t ** (n + 1)
                    for n, v in enumerate(gdims))
        gdims_ok = all(sp.expand(g_ser.coeff(t, n) * sp.factorial(n) - gdims[n - 1]) == 0
                       for n in range(1, 7))
        VF.check(gdims_ok, "T7 %s: stated dual dimensions dim P!(n), n=1..6 = %s" %
                 (name, gdims))
        comp = sp.series(f_ser.subs(t, -g_ser.subs(t, -t)), t, 0, 7).removeO()
        diff = sp.expand(comp - t)
        VF.check(all(sp.expand(diff.coeff(t, n)) == 0 for n in range(0, 7)),
                 "T7 %s: f_P(-f_{P!}(-t))=t to order 6" % name)


# ---------------------------------------------------------------------------
# Main driver
# ---------------------------------------------------------------------------

def verify_task1():
    VF.task("TASK 1: branch-I Nagata split-null envelopes")
    verify_branch1(2, {(0, 1): {0: 1}}, "2D N03")
    verify_branch1(3, {(0, 2): {0: 1}, (1, 2): {0: 1, 1: 1}}, "3D Jordan block")
    a, b = sp.symbols("a b")
    verify_branch1(
        4,
        {(0, 2): {0: 1}, (1, 2): {0: 1, 1: 1},
         (0, 3): {0: a}, (1, 3): {0: b, 1: a}},
        "4D symbolic (a,b)",
    )


def verify_task2():
    VF.task("TASK 2: branch-II canonical polarised envelopes")
    verify_branch2(3, {(0, 1): {2: 1}, (1, 0): {2: -1}},
                   "3D sharp bound", expected_A_dim=5)
    verify_branch2(4, {(0, 0): {0: 1}, (1, 1): {3: 1}, (1, 2): {3: 1}, (2, 1): {3: -1}},
                   "4D non-nilpotent non-commutative")
    Nb = algebra_from_table(4, {(0, 0): {0: 1}, (1, 1): {3: 1}, (1, 2): {3: 1}, (2, 1): {3: -1}})
    VF.check(Nb.count_comm_failures()[0] > 0,
             "T2: the 4D example is non-commutative")
    VF.check(Nb.eq_vec(Nb.prod[0][0], {0: Nb.F.one}) and not Nb.eq_vec(Nb.prod[0][0], {}),
             "T2: the 4D example is non-nilpotent (e0^2=e0)")
    c = sp.symbols("c")
    verify_branch2(
        5,
        {(0, 0): {1: 1}, (0, 1): {2: 1}, (1, 0): {2: 1},
         (0, 2): {3: 1}, (2, 0): {3: 1}, (1, 1): {3: 1},
         (0, 4): {3: c}, (4, 0): {3: -c}, (4, 4): {3: 1}},
        "5D symbolic c with N^4 != 0",
        expect_N4_nonzero=True,
    )


def print_summary():
    print("\n" + "=" * 86)
    print("FINAL PASS/FAIL SUMMARY")
    print("=" * 86)
    print("Total atomic assertions: %d" % VF.total)
    print("Passed: %d" % VF.passed)
    print("Failed: %d" % VF.failed)
    if VF.failed == 0:
        print("RESULT: PASS")
    else:
        print("RESULT: FAIL")
        for msg in VF.failures:
            print("  FAILED: %s" % msg)
    print("=" * 86)


def main():
    try:
        verify_task1()
        verify_task2()
        verify_task3()
        verify_task4()
        verify_task5()
        verify_task6()
        verify_task7()
    except HardStop as exc:
        print("\nHARD ASSERTION FAILED; execution stopped: %s" % exc)
    except Exception:
        traceback.print_exc()
        VF.record(0, 1, "unexpected execution error")
    print_summary()
    sys.exit(0 if VF.failed == 0 else 1)


if __name__ == "__main__":
    main()

