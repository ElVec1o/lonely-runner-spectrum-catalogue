/-!
# Gen5: kernel checker for the five-speed YGB flag-tree certificate with the rules R+, U, S+, polygons

No imports (core Lean only). One certificate item is a depth-2 representative `Rep` of the five-speed tree
(rank-3 lattice `Λ₂ = ℤ⁵ ∩ ⟨h₁,h₂⟩^⊥`, basis rows `b`), its alive balls, and the list of its children. The checker
`checkRep` recomputes, for every class `c ∈ ℤ³` of a box, the exact integer tests (ellipsoid bound, (R), R+, U,
(S) against every ball) and demands that the classes surviving all tests are exactly the listed children; each
child is then closed by an S+ point (`dead`), listed as critical / non-admissible, or is a leaf whose lines
`c' ∈ ℤ²` in a box are run through (R), R+, U, the ball bound and the alive polygon, the survivors being exactly
the listed lines, each with a time witness, a zero/duplicate entry, or listed as found.

What the checker proves (soundness theorem `checkRep_sound` in `Sound.lean`) is the finite arithmetic statement
`RepStmt`; the geometric meaning of each test (Lemmas 14.1, 14.2, R+, U, S+, polygon, box cover) is NOT proved
here and is listed as explicit hypotheses in `Hyp.lean`.

Format of the source certificate: `GEN5_FORMAT.md` (next to the generator).  Generator: `ygb_exact`.
-/

namespace Gen5

/-- Evaluate a natural before passing it on (kernel sharing idiom of `RiffordN5/Check.lean`). -/
def force {α : Sort _} (x : Nat) (k : Nat → α) : α :=
  Nat.casesOn (motive := fun _ => α) x (k 0) (fun m => k (Nat.succ m))

/-- Evaluate an integer before passing it on. -/
def forceI {α : Sort _} (x : Int) (k : Int → α) : α :=
  Int.casesOn (motive := fun _ => α) x (fun n => force n fun m => k (Int.ofNat m))
    (fun n => force n fun m => k (Int.negSucc m))

theorem force_eq {α : Sort _} (x : Nat) (k : Nat → α) : force x k = k x := by
  cases x <;> rfl

theorem forceI_eq {α : Sort _} (x : Int) (k : Int → α) : forceI x k = k x := by
  cases x <;> simp [forceI, force_eq]

def dot : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

def P40 : Int := 1099511627776
def P60 : Int := 1152921504606846976
def P20 : Int := 1048576

/-- distance of `x` to the nearest multiple of `m` (`m > 0`). -/
def dist (x m : Int) : Int := min (x % m) (m - x % m)

/-- `0 ≤ x ≤ B` as integers, `-B ≤ x`. -/
def inBox (B : Nat) (x : Int) : Bool := decide (-(B : Int) ≤ x) && decide (x ≤ (B : Int))

/-- `[-B, B]` as a list. -/
def rangeZ (B : Nat) : List Int := (List.range (2 * B + 1)).map (fun (i : Nat) => (i : Int) - (B : Int))

/-- `[1, B]` as a list. -/
def rangeP (B : Nat) : List Int := (List.range B).map (fun (i : Nat) => (i : Int) + 1)

/-! ## data -/

/-- precomputed rep data for the fast path -/
structure RF where
  a00p : Nat
  a00n : Nat
  a01p : Nat
  a01n : Nat
  a02p : Nat
  a02n : Nat
  a11p : Nat
  a11n : Nat
  a12p : Nat
  a12n : Nat
  a22p : Nat
  a22n : Nat
  b0p : Nat
  b0n : Nat
  b1p : Nat
  b1n : Nat
  b2p : Nat
  b2n : Nat
  D : Nat
  Dm : Nat
  /-- `36 r²` -/
  r36 : Nat
  /-- `21 D 2^60` -/
  tell : Nat
  /-- `3 D²` -/
  tr : Nat
  /-- `D²` -/
  dd : Nat
  /-- balls `(t0, t1, t2, 3 r²)` -/
  bs : List (Nat × Nat × Nat × Nat)
  deriving DecidableEq

structure LF where
  a11p : Nat
  a11n : Nat
  a12p : Nat
  a12n : Nat
  a22p : Nat
  a22n : Nat
  b0p : Nat
  b0n : Nat
  b1p : Nat
  b1n : Nat
  D : Nat
  Dm : Nat
  /-- `4 r²` -/
  r4 : Nat
  /-- `D 2^60` -/
  tell : Nat
  tr : Nat
  dd : Nat
  q : Nat
  off : Nat
  vs : List (Nat × Nat × Nat × Nat)
  deriving DecidableEq



structure Ball where
  t : List Int
  r : Int

inductive Res
  | W (a q : Int)
  | Z
  | F

structure Line where
  c1 : Int
  c2 : Int
  res : Res

/-- a leaf (rank-2 lattice `Λ' = {Σ yᵢ bᵢ : y·c = 0}` with basis rows `M b`). -/
structure Leaf where
  M : List (List Int)
  y : List Int
  J : List (Nat × List Int)
  ball : Ball
  kap : List Int
  q : Int
  poly : List (Int × Int)
  e1 : Nat
  e2 : Nat
  pp : List Nat
  /-- integer right inverse of the leaf basis rows: `bp X = I₂` -/
  X : List (List Int)
  fast : LF
  lines : List Line

inductive Kind
  | dead (tau : List Int)
  | crit (M : List (List Int))
  | nadm (M : List (List Int))
  | leaf (L : Leaf)

structure Child where
  c : List Int
  k : Kind

/-- depth-2 representative. `g` = Gram (row-major 3×3), `adj` = adjugate, `D = det g`, `Dm = |h₁|²`,
`ab = adj β` with `βᵢ = bᵢ·e`, `wn j = [bᵀ adj b]_{jj}`; all verified by `repDataOK`. -/
structure Rep where
  h1 : List Int
  h2 : List Int
  b : List (List Int)
  e : List Int
  g : List Int
  adj : List Int
  D : Int
  Dm : Int
  ab : List Int
  wn : List Int
  J : List (Nat × List Int)
  balls : List Ball
  B : List Nat
  /-- integer right inverse of the basis rows: `b X = I₃` (so `b : ℤ⁵ → ℤ³` is onto) -/
  X : List (List Int)
  fast : RF
  children : List Child

/-! ## small linear algebra on lists -/

def col (b : List (List Int)) (j : Nat) : List Int := b.map (fun r => r.getD j 0)

def matVec (a : List (List Int)) (v : List Int) : List Int := a.map (fun r => dot r v)

/-- `vᵀ A` for `A` given by rows. -/
def vecMat (v : List Int) (a : List (List Int)) : List Int :=
  (List.range ((a.headD []).length)).map (fun j => dot v (col a j))

def gram (b : List (List Int)) : List (List Int) := b.map (fun r => b.map (fun s => dot r s))

def rows3 (l : List Int) : List (List Int) := [l.take 3, (l.drop 3).take 3, (l.drop 6).take 3]

def det3 (m : List Int) : Int :=
  match m with
  | [a, b, c, d, e, f, g, h, i] => a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
  | _ => 0

def adj3 (m : List Int) : List Int :=
  match m with
  | [a, b, c, d, e, f, g, h, i] =>
    [e * i - f * h, -(b * i - c * h), b * f - c * e,
     -(d * i - f * g), a * i - c * g, -(a * f - c * d),
     d * h - e * g, -(a * h - b * g), a * e - b * d]
  | _ => []

def flat (m : List (List Int)) : List Int := m.foldr (· ++ ·) []

/-- 4×4 determinant (row-major list), Laplace expansion along the first row -/
def det4 (m : List Int) : Int :=
  let a := fun i j => m.getD (4 * i + j) 0
  let minor := fun (j : Nat) => det3 ((List.range 3).flatMap fun i =>
    ((List.range 4).filter (· != j)).map fun k => a (i + 1) k)
  a 0 0 * minor 0 - a 0 1 * minor 1 + a 0 2 * minor 2 - a 0 3 * minor 3

/-- `b X = I_r` for `r` rows -/
def rightInvOK (b X : List (List Int)) (r : Nat) : Bool :=
  X.length == 5 && X.all (fun row => row.length == r) &&
  (List.range r).all fun i => (List.range r).all fun j =>
    dot (b.getD i []) (X.map fun row => row.getD j 0) == if i = j then 1 else 0

/-- quadratic form `cᵀ A c` for a row-major square matrix `A` of size `c.length`. -/
def quad (a : List Int) (c : List Int) : Int :=
  dot c (matVec ((List.range c.length).map (fun i => (a.drop (i * c.length)).take c.length)) c)

def wnOf (b : List (List Int)) (adj : List Int) (n : Nat) : List Int :=
  (List.range n).map (fun j => quad adj (col b j))

def zeroVec (n : Nat) : List Int := List.replicate n 0

def unitVec (n j : Nat) : List Int := (List.range n).map (fun x => if x = j then 1 else 0)

/-! ## rep-level data checks (once per rep) -/

def gcdL (l : List Int) : Nat := l.foldl (fun g x => Nat.gcd g x.natAbs) 0

def repDataOK (R : Rep) : Bool :=
  R.h1.length == 5 && R.h2.length == 5 && R.b.length == 3 && R.b.all (fun r => r.length == 5) &&
  gcdL R.h1 == 1 &&
  R.b.all (fun r => dot r R.h1 == 0 && dot r R.h2 == 0) &&
  dot R.e R.h1 == 0 && dot R.e R.h2 == 1 && R.e.length == 5 &&
  R.g == flat (gram R.b) && R.adj == adj3 R.g && R.D == det3 R.g && decide (0 < R.D) &&
  R.Dm == dot R.h1 R.h1 && R.Dm == det4 (flat (gram (R.b ++ [R.e]))) && decide (0 < R.Dm) &&
  rightInvOK R.b R.X 3 &&
  R.ab == matVec (rows3 R.adj) (matVec R.b R.e) &&
  R.wn == wnOf R.b R.adj 5 &&
  R.J.all (fun p => vecMat p.2 R.b == unitVec 5 p.1 && p.2.length == 3) &&
  R.B.length == 3

/-- validity of a ball `(t, r)` of a node with basis `b`, det `D`, weights `wn` (`n = 5`):
`r ≥ 0` and for all `j`: `a_j = 5 dist(t·b_j, 2^40) - 2^40 > 0`, `r² 25 2^20 wn_j ≤ a_j² D`. -/
def ballOK (b : List (List Int)) (D : Int) (wn : List Int) (bl : Ball) : Bool :=
  decide (0 ≤ bl.r) && bl.t.length == b.length && bl.t.all (fun x => decide (0 ≤ x)) &&
  (List.range 5).all (fun j =>
    forceI (5 * dist (dot bl.t (col b j)) P40 - P40) fun a =>
      decide (0 < a) && decide (bl.r * bl.r * 25 * P20 * wn.getD j 0 ≤ a * a * D))

def rmaxOf (bs : List Ball) : Int := bs.foldl (fun m bl => max m bl.r) 0

/-! ## per-class tests at the rep (children of a depth-2 node, n = 5) -/

/-- first nonzero entry positive -/
def normalized : List Int → Bool
  | [] => false
  | x :: xs => if x = 0 then normalized xs else decide (0 < x)

/-- ellipsoid bound for children of a depth-2 node: `m < C₂/(4ρ²)`, `C₂ = 7/3`: `4 r² N 9 < 21 D 2^60`. -/
def inEllR (R : Rep) (r N : Int) : Bool := decide (4 * r * r * N * 9 < 21 * R.D * P60)

/-- (R): `4 N Dm ≥ 3 D²` -/
def oldR (D Dm N : Int) : Bool := decide (3 * D * D ≤ 4 * N * Dm)

/-- (R+): `N Dm + a² ≥ D²`, `a = dist(c·ab, D)` -/
def rplus (D Dm N : Int) (ab c : List Int) : Bool :=
  forceI (dist (dot c ab) D) fun a => decide (D * D ≤ N * Dm + a * a)

/-- U: `J` = free coordinates with `e_j = Σ yᵢ bᵢ`; `h_j = y·c`; sign from the first nonzero
`cᵢ - Σ_{j∈J} h_j b_{ij}`; then the J-entries carry that sign (or one common sign) and |h_j| is nonincreasing. -/
def signFirst : List Int → Int
  | [] => 0
  | x :: xs => if x = 0 then signFirst xs else (if 0 < x then 1 else -1)

def nonincAbs : List Int → Bool
  | a :: b :: rest => decide (b.natAbs ≤ a.natAbs) && nonincAbs (b :: rest)
  | _ => true

def uKeep (b : List (List Int)) (J : List (Nat × List Int)) (c : List Int) : Bool :=
  match J with
  | [] => true
  | _ =>
    let hs := J.map (fun p => dot p.2 c)
    let red := (List.range c.length).map (fun i =>
      c.getD i 0 - dot hs (J.map (fun p => (b.getD i []).getD p.1 0)))
    let sg := signFirst red
    (if sg = 0 then (hs.all (fun x => decide (0 ≤ x)) || hs.all (fun x => decide (x ≤ 0)))
     else hs.all (fun x => decide (0 ≤ sg * x))) && nonincAbs hs

/-- (S) at a depth-2 node (n = 5, t = 1): the child survives the ball iff `(r² N - u² D) 3 < D 2^60`,
`u = ⌈dist(c·t, 2^40)/2^10⌉`. -/
def sSurv (D N : Int) (c : List Int) (bl : Ball) : Bool :=
  forceI ((dist (dot c bl.t) P40 + 1023) / 1024) fun u =>
    decide ((bl.r * bl.r * N - u * u * D) * 3 < D * P60)

/-- (S) with the centre given coordinatewise. -/
def sSurv3 (D N x y z : Int) (bl : Ball) : Bool :=
  match bl.t with
  | [t0, t1, t2] =>
    forceI ((dist (x * t0 + y * t1 + z * t2) P40 + 1023) / 1024) fun u =>
      decide ((bl.r * bl.r * N - u * u * D) * 3 < D * P60)
  | _ => false

def norm3 (x y z : Int) : Bool :=
  if x = 0 then (if y = 0 then decide (0 < z) else decide (0 < y)) else decide (0 < x)

/-! ## fast path: signed integers as pairs of naturals `(p, n)`, value `p - n`

Every per-class test of the two enumerations runs on naturals only (GMP-accelerated kernel operations).
Every shortcut that could misreport returns "keep" (the class must then be listed), never "kill". -/

/-- `x ↦ (x⁺, x⁻)` -/
def pos (x : Int) : Nat := x.toNat
def neg (x : Int) : Nat := (-x).toNat

/-- `[-B, B]` as pairs, in increasing order. -/
def rangeZP (B : Nat) : List (Nat × Nat) := (List.range (2 * B + 1)).map fun i => (i - B, B - i)
/-- `[1, B]` as pairs. -/
def rangePP (B : Nat) : List (Nat × Nat) := (List.range B).map fun i => (i + 1, 0)

def toI (x : Nat × Nat) : Int := Int.subNatNat x.1 x.2

/-- product of a signed coefficient `(ap, an)` with `u v` (pairs), returned to a continuation -/
def term {α : Sort _} (ap an up un vp vn : Nat) (k : Nat → Nat → α) : α :=
  force (Nat.add (Nat.mul ap up) (Nat.mul an un)) fun sp =>
  force (Nat.add (Nat.mul ap un) (Nat.mul an up)) fun sn =>
  force (Nat.add (Nat.mul sp vp) (Nat.mul sn vn)) fun tp =>
  force (Nat.add (Nat.mul sp vn) (Nat.mul sn vp)) fun tn => k tp tn

/-- distance of `p - n` to `M ℤ` (`M > 0`) -/
def distP (p n M : Nat) : Nat :=
  force (Nat.mod (Nat.add p (Nat.mul n (Nat.sub M 1))) M) fun sm => Nat.min sm (Nat.sub M sm)

def mkRF (R : Rep) (r : Int) : RF :=
  let a := fun i => R.adj.getD i 0
  let b := fun i => R.ab.getD i 0
  ⟨pos (a 0), neg (a 0), pos (a 1), neg (a 1), pos (a 2), neg (a 2), pos (a 4), neg (a 4), pos (a 5), neg (a 5),
   pos (a 8), neg (a 8), pos (b 0), neg (b 0), pos (b 1), neg (b 1), pos (b 2), neg (b 2),
   R.D.toNat, R.Dm.toNat, (36 * r * r).toNat, (21 * R.D * P60).toNat, (3 * R.D * R.D).toNat, (R.D * R.D).toNat,
   R.balls.map fun bl => ((bl.t.getD 0 0).toNat, (bl.t.getD 1 0).toNat, (bl.t.getD 2 0).toNat, (3 * bl.r * bl.r).toNat)⟩

/-- (S) for one ball on the fast path: survive iff `3 r² N < D 2^60 + 3 u² D` -/
def sSurvF (D N xp xn yp yn zp zn : Nat) (bl : Nat × Nat × Nat × Nat) : Bool :=
  force (Nat.add (Nat.add (Nat.mul xp bl.1) (Nat.mul yp bl.2.1)) (Nat.mul zp bl.2.2.1)) fun sp =>
  force (Nat.add (Nat.add (Nat.mul xn bl.1) (Nat.mul yn bl.2.1)) (Nat.mul zn bl.2.2.1)) fun sn =>
  force (Nat.div (Nat.add (distP sp sn 1099511627776) 1023) 1024) fun u =>
  Nat.blt (Nat.mul bl.2.2.2 N) (Nat.add (Nat.mul D 1152921504606846976) (Nat.mul 3 (Nat.mul (Nat.mul u u) D)))

/-- the per-class test at a rep (n = 5, depth 2), class `(x, y, z)` as pairs. -/
def keep3F (R : Rep) (F : RF) (xp xn yp yn zp zn : Nat) : Bool :=
  term F.a00p F.a00n xp xn xp xn fun p0 n0 => term F.a11p F.a11n yp yn yp yn fun p1 n1 =>
  term F.a22p F.a22n zp zn zp zn fun p2 n2 => term F.a01p F.a01n xp xn yp yn fun p3 n3 =>
  term F.a02p F.a02n xp xn zp zn fun p4 n4 => term F.a12p F.a12n yp yn zp zn fun p5 n5 =>
  force (Nat.add (Nat.add (Nat.add p0 p1) p2) (Nat.mul 2 (Nat.add (Nat.add p3 p4) p5))) fun Np =>
  force (Nat.add (Nat.add (Nat.add n0 n1) n2) (Nat.mul 2 (Nat.add (Nat.add n3 n4) n5))) fun Nn =>
  -- N < 0 is impossible (positive definite); if it occurred, keep
  Nat.blt Np Nn ||
  (force (Nat.sub Np Nn) fun N =>
    Nat.blt (Nat.mul F.r36 N) F.tell && Nat.ble F.tr (Nat.mul (Nat.mul 4 F.Dm) N) &&
    Nat.beq (Nat.gcd (Nat.gcd (Nat.add xp xn) (Nat.add yp yn)) (Nat.add zp zn)) 1 &&
    (force (Nat.add (Nat.add (Nat.add (Nat.mul xp F.b0p) (Nat.mul xn F.b0n)) (Nat.add (Nat.mul yp F.b1p) (Nat.mul yn F.b1n)))
                    (Nat.add (Nat.mul zp F.b2p) (Nat.mul zn F.b2n))) fun Ap =>
     force (Nat.add (Nat.add (Nat.add (Nat.mul xp F.b0n) (Nat.mul xn F.b0p)) (Nat.add (Nat.mul yp F.b1n) (Nat.mul yn F.b1p)))
                    (Nat.add (Nat.mul zp F.b2n) (Nat.mul zn F.b2p))) fun An =>
     force (distP Ap An F.D) fun a => Nat.ble F.dd (Nat.add (Nat.mul N F.Dm) (Nat.mul a a))) &&
    uKeep R.b R.J [toI (xp, xn), toI (yp, yn), toI (zp, zn)] &&
    F.bs.all (sSurvF F.D N xp xn yp yn zp zn))

/-- the classes of the box that pass every test, in lexicographic order -/
def survRep (R : Rep) : List (List Int) :=
  let F := R.fast
  let k := fun (x y z : Nat × Nat) => keep3F R F x.1 x.2 y.1 y.2 z.1 z.2
  let out := fun (x y z : Nat × Nat) => [toI x, toI y, toI z]
  (((rangePP (R.B.getD 2 0)).filter fun z => k (0, 0) (0, 0) z).map fun z => out (0, 0) (0, 0) z) ++
  ((rangePP (R.B.getD 1 0)).flatMap fun y => ((rangeZP (R.B.getD 2 0)).filter fun z => k (0, 0) y z).map
      fun z => out (0, 0) y z) ++
  ((rangePP (R.B.getD 0 0)).flatMap fun x => (rangeZP (R.B.getD 1 0)).flatMap fun y =>
    ((rangeZP (R.B.getD 2 0)).filter fun z => k x y z).map fun z => out x y z)

/-! ## children -/

/-- `M` (2×3) spans `{y : y·c = 0}`: `M c = 0` and `det(M G Mᵀ) = N`. -/
def mOK (R : Rep) (M : List (List Int)) (c : List Int) (N : Int) : Bool :=
  M.length == 2 && M.all (fun r => r.length == 3 && dot r c == 0) &&
  (let G' := gram' (rows3 R.g) M
   G'.getD 0 0 * G'.getD 3 0 - G'.getD 1 0 * G'.getD 2 0 == N)
where
  gram' (g : List (List Int)) (M : List (List Int)) : List Int :=
    flat (M.map fun r => M.map fun s => dot r (matVec g s))

/-- S+ (t = 1, `C₁ = 1`): point `x = τ b / 2^40` with `c·τ ≡ 0`; for all j: `5 d_j ≥ Q` and
`3 N² (5 d_j - Q)² ≥ 25 Q² (wn_j N - q_j²)`, `q_j = [bᵀ adj c]_j`. -/
def deadOK (R : Rep) (c tau : List Int) (N : Int) : Bool :=
  tau.length == 3 && (dot c tau) % P40 == 0 &&
  (let ac := matVec (rows3 R.adj) c
   (List.range 5).all fun j =>
    forceI (dist (dot tau (col R.b j)) P40) fun d =>
    forceI (dot (col R.b j) ac) fun qj =>
      decide (P40 ≤ 5 * d) &&
      decide (25 * P40 * P40 * (R.wn.getD j 0 * N - qj * qj) ≤ 3 * N * N * (5 * d - P40) * (5 * d - P40)))

/-- non-admissible: a zero column, or two columns equal up to sign -/
def nadmOK (bp : List (List Int)) : Bool :=
  (List.range 5).any (fun j => (col bp j).all (· == 0)) ||
  (List.range 5).any (fun j => (List.range 5).any (fun l =>
    decide (j < l) && (col bp j == col bp l || col bp j == (col bp l).map (fun x => -x))))

/-! ## leaves -/

structure LD where
  bp : List (List Int)
  D : Int
  Dm : Int
  a11 : Int
  a12 : Int
  a22 : Int
  ab : List Int
  wn : List Int

def leafData (R : Rep) (L : Leaf) : LD :=
  let bp := L.M.map (fun r => vecMat r R.b)
  let g11 := dot (bp.getD 0 []) (bp.getD 0 [])
  let g12 := dot (bp.getD 0 []) (bp.getD 1 [])
  let g22 := dot (bp.getD 1 []) (bp.getD 1 [])
  let ep := vecMat L.y R.b
  let be := matVec bp ep
  let ab := [g22 * be.getD 0 0 - g12 * be.getD 1 0, -g12 * be.getD 0 0 + g11 * be.getD 1 0]
  ⟨bp, g11 * g22 - g12 * g12, R.D, g22, -g12, g11, ab,
   (List.range 5).map fun j => quad [g22, -g12, -g12, g11] (col bp j)⟩

/-- line resolution: time witness `a/q` (all `5 dist(v_j a, q) ≥ q`), zero/duplicate entry, or found. -/
def resOK (v : List Int) : Res → Bool
  | .W a q => decide (0 < q) && v.all (fun x => decide (q ≤ 5 * dist (x * a) q))
  | .Z => v.any (· == 0) ||
      (List.range 5).any (fun j => (List.range 5).any (fun l =>
        decide (j < l) && (v.getD j 0).natAbs == (v.getD l 0).natAbs))
  | .F => true

def lineVec (bp : List (List Int)) (c1 c2 : Int) : List Int :=
  (List.range 5).map fun x => -c2 * (bp.getD 0 []).getD x 0 + c1 * (bp.getD 1 []).getD x 0

/-- polygon kill: some integer in `[min c·p, max c·p] / q` -/
def polyKill (q : Int) (poly : List (Int × Int)) (c1 c2 : Int) : Bool :=
  match poly.map (fun p => c1 * p.1 + c2 * p.2) with
  | [] => false
  | x :: xs =>
    let lo := xs.foldl min x
    let hi := xs.foldl max x
    decide (q * (-((-lo) / q)) ≤ hi)

/-- polygon vertices alive: `κ_j + 1/5 ≤ β_j·p ≤ κ_j + 4/5`. -/
def polyOK (bp : List (List Int)) (L : Leaf) : Bool :=
  decide (0 < L.q) && L.kap.length == 5 && decide (3 ≤ L.poly.length) &&
  L.poly.all fun p => (List.range 5).all fun j =>
    forceI ((bp.getD 0 []).getD j 0 * p.1 + (bp.getD 1 []).getD j 0 * p.2) fun s =>
      decide (L.q * (5 * L.kap.getD j 0 + 1) ≤ 5 * s) && decide (5 * s ≤ L.q * (5 * L.kap.getD j 0 + 4))

/-- polygon test on the fast path. `vs` = vertices as `(px⁺, px⁻, py⁺, py⁻)`, `off` = offset (a multiple of `q`).
Not killed iff every value `w = c·p + off` is ≥ 0, has the same quotient by `q` and is not divisible by `q`.
Returns `true` = keep (not killed, or offset too small). -/
def polyKeepF (q off c1p c1n c2p c2n : Nat) (vs : List (Nat × Nat × Nat × Nat)) : Bool :=
  let w := fun (v : Nat × Nat × Nat × Nat) =>
    (Nat.add (Nat.add (Nat.add (Nat.mul c1p v.1) (Nat.mul c1n v.2.1)) (Nat.add (Nat.mul c2p v.2.2.1) (Nat.mul c2n v.2.2.2))) off,
     Nat.add (Nat.add (Nat.mul c1p v.2.1) (Nat.mul c1n v.1)) (Nat.add (Nat.mul c2p v.2.2.2) (Nat.mul c2n v.2.2.1)))
  match vs with
  | [] => true
  | v0 :: rest =>
    let p0 := w v0
    Nat.blt p0.1 p0.2 ||
    (force (Nat.sub p0.1 p0.2) fun w0 => force (Nat.div w0 q) fun k0 =>
      (rest.any fun v => let p := w v; Nat.blt p.1 p.2) ||
      (Nat.beq (Nat.mod w0 q) 0 == false &&
       rest.all fun v => let p := w v; force (Nat.sub p.1 p.2) fun wv =>
         Nat.beq (Nat.div wv q) k0 && !(Nat.beq (Nat.mod wv q) 0)))

/-- the offset: `q (1 + (e1 max|px| + e2 max|py|) / q)` -/
def mkLF (L : Leaf) (d : LD) : LF :=
  let mx := L.poly.foldl (fun m p => max m p.1.natAbs) 0
  let my := L.poly.foldl (fun m p => max m p.2.natAbs) 0
  let q := L.q.toNat
  ⟨pos d.a11, neg d.a11, pos d.a12, neg d.a12, pos d.a22, neg d.a22, pos (d.ab.getD 0 0), neg (d.ab.getD 0 0),
   pos (d.ab.getD 1 0), neg (d.ab.getD 1 0), d.D.toNat, d.Dm.toNat, (4 * L.ball.r * L.ball.r).toNat,
   (d.D * P60).toNat, (3 * d.D * d.D).toNat, (d.D * d.D).toNat, q, q * (1 + (L.e1 * mx + L.e2 * my) / q),
   L.poly.map fun p => (pos p.1, neg p.1, pos p.2, neg p.2)⟩

def keep2F (L : Leaf) (bp : List (List Int)) (F : LF) (c1p c1n c2p c2n : Nat) : Bool :=
  Nat.beq (Nat.gcd (Nat.add c1p c1n) (Nat.add c2p c2n)) 1 &&
  polyKeepF F.q F.off c1p c1n c2p c2n F.vs &&
  (term F.a11p F.a11n c1p c1n c1p c1n fun p0 n0 => term F.a22p F.a22n c2p c2n c2p c2n fun p1 n1 =>
   term F.a12p F.a12n c1p c1n c2p c2n fun p2 n2 =>
   force (Nat.add (Nat.add p0 p1) (Nat.mul 2 p2)) fun Np => force (Nat.add (Nat.add n0 n1) (Nat.mul 2 n2)) fun Nn =>
   Nat.blt Np Nn ||
   (force (Nat.sub Np Nn) fun N =>
     Nat.blt (Nat.mul F.r4 N) F.tell && Nat.ble F.tr (Nat.mul (Nat.mul 4 F.Dm) N) &&
     (force (Nat.add (Nat.add (Nat.mul c1p F.b0p) (Nat.mul c1n F.b0n)) (Nat.add (Nat.mul c2p F.b1p) (Nat.mul c2n F.b1n))) fun Ap =>
      force (Nat.add (Nat.add (Nat.mul c1p F.b0n) (Nat.mul c1n F.b0p)) (Nat.add (Nat.mul c2p F.b1n) (Nat.mul c2n F.b1p))) fun An =>
      force (distP Ap An F.D) fun a => Nat.ble F.dd (Nat.add (Nat.mul N F.Dm) (Nat.mul a a))) &&
     uKeep bp L.J [toI (c1p, c1n), toI (c2p, c2n)]))

def survLeaf (L : Leaf) (d : LD) : List (Int × Int) :=
  let F := L.fast
  let k := fun (x y : Nat × Nat) => keep2F L d.bp F x.1 x.2 y.1 y.2
  (((rangePP L.e2).filter fun y => k (0, 0) y).map fun y => ((0 : Int), toI y)) ++
  ((rangePP L.e1).flatMap fun x => ((rangeZP L.e2).filter fun y => k x y).map fun y => (toI x, toI y))

/-- leaf box bound, per coordinate `i`: either the ellipse bound `(e_i+1)² 4 r² > g'_ii 2^60`, or the
parallelogram bound from `δ₁ = p_a - p_b`, `δ₂ = p_c - p_d` (`pp = [a,b,c,d]`):
`(e_i+1) |det(δ₁,δ₂)| ≥ q (|δ₁_{i'}| + |δ₂_{i'}|)`, `i'` the other coordinate. -/
def leafBoxOK (L : Leaf) (d : LD) : Bool :=
  let p := fun k => L.poly.getD (L.pp.getD k 0) (0, 0)
  let d1 := ((p 0).1 - (p 1).1, (p 0).2 - (p 1).2)
  let d2 := ((p 2).1 - (p 3).1, (p 2).2 - (p 3).2)
  let dt := (d1.1 * d2.2 - d1.2 * d2.1).natAbs
  let e1 : Int := (L.e1 : Int) + 1
  let e2 : Int := (L.e2 : Int) + 1
  (decide (d.a22 * P60 < e1 * e1 * 4 * L.ball.r * L.ball.r) ||
    (decide (0 < dt) && decide (L.q * ((d1.2.natAbs : Int) + d2.2.natAbs) ≤ e1 * dt))) &&
  (decide (d.a11 * P60 < e2 * e2 * 4 * L.ball.r * L.ball.r) ||
    (decide (0 < dt) && decide (L.q * ((d1.1.natAbs : Int) + d2.1.natAbs) ≤ e2 * dt)))

def leafOK (R : Rep) (c : List Int) (N : Int) (L : Leaf) : Bool :=
  mOK R L.M c N && L.y.length == 3 && dot L.y c == 1 &&
  (let d := leafData R L
   decide (0 < d.D) && R.D == det3 (flat (gram (d.bp ++ [vecMat L.y R.b]))) && rightInvOK d.bp L.X 2 &&
   L.J.all (fun p => p.2.length == 2 && vecMat p.2 d.bp == unitVec 5 p.1) &&
   ballOK d.bp d.D d.wn L.ball && polyOK d.bp L && leafBoxOK L d &&
   mkLF L d == L.fast && survLeaf L d == L.lines.map (fun l => (l.c1, l.c2)) &&
   L.lines.all (fun l => resOK (lineVec d.bp l.c1 l.c2) l.res))

def childOK (R : Rep) (ch : Child) : Bool :=
  ch.c.length == 3 &&
  forceI (quad R.adj ch.c) fun N =>
  match ch.k with
  | .dead tau => deadOK R ch.c tau N
  | .crit M => mOK R M ch.c N
  | .nadm M => mOK R M ch.c N && nadmOK (M.map (fun r => vecMat r R.b))
  | .leaf L => leafOK R ch.c N L

/-- box bound: `(B_i + 1)² 4 r² 9 > 21 g_ii 2^60` (so the box contains the ellipsoid, given Cauchy-Schwarz). -/
def boxOK (R : Rep) (r : Int) : Bool :=
  (List.range 3).all fun i =>
    forceI ((R.B.getD i 0 : Int) + 1) fun B1 =>
      decide (21 * R.g.getD (4 * i) 0 * P60 < B1 * B1 * 4 * r * r * 9)

def checkTop (R : Rep) : Bool :=
  repDataOK R && R.balls.all (ballOK R.b R.D R.wn) && decide (0 < rmaxOf R.balls) &&
  forceI (rmaxOf R.balls) fun r =>
    boxOK R r && mkRF R r == R.fast && survRep R == R.children.map (·.c)

def checkRep (R : Rep) : Bool := checkTop R && R.children.all (childOK R)

end Gen5
