import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Basic

/-!
# FIFO histories of the spin response recursion

A token stores its actual signed steps in reverse genealogical order.
The history word lists all draws. The queue retains its order under deletions.
The optional token is the parent removed by a contact.
-/

namespace HighD.History

abbrev Step (d : ℕ) := Fin d × Bool
abbrev Word (d : ℕ) := List (Step d)
abbrev Queue (d : ℕ) := List (Word d)
abbrev Matching (d : ℕ) := List (Word d × Word d)
variable {d : ℕ}

/-- Signed displacement of one letter. -/
def delta (i : Fin d) (s : Step d) : ℤ :=
  if i = s.1 then (if s.2 then 1 else -1) else 0

def coord (i : Fin d) (w : Word d) : ℤ := (w.map (delta i)).sum

def site (a : Word d) : Fin d → ℤ := fun i => coord i a

def total (i : Fin d) (q : Queue d) : ℤ := (q.map (coord i)).sum

def children (a w : Word d) : Queue d := w.map (fun s => s :: a)

/-- Remove pairs at equal sites. This allows every order of cancellation,
including immediate cancellation on arrival. -/
inductive Cancel : Queue d → Queue d → Prop where
  | done (q) : Cancel q q
  | pair (u v w : Queue d) (a b : Word d) {q : Queue d}
      (same : site a = site b) (rest : Cancel (u ++ v ++ w) q) :
      Cancel (u ++ a :: (v ++ b :: w)) q

theorem Cancel.sub {x y : Queue d} (h : Cancel x y) : y.Sublist x := by
  induction h with
  | done => exact List.Sublist.refl _
  | pair u v w a b _ _ ih =>
    refine ih.trans ?_
    rw [List.append_assoc]
    exact (List.Sublist.refl u).append (((List.Sublist.refl v).append
      ((List.Sublist.refl w).cons b)).cons a)

theorem Cancel.parity {x y : Queue d} (h : Cancel x y) (i : Fin d) :
    total i y % 2 = total i x % 2 := by
  induction h with
  | done => rfl
  | pair u v w a b same _ ih =>
    have e : coord i a = coord i b := congrFun same i
    simp only [total, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at *
    omega

theorem Cancel.population {x y : Queue d} (h : Cancel x y) :
    y.length % 2 = x.length % 2 := by
  induction h with
  | done => rfl
  | pair u v w a b same _ ih =>
    simp only [List.length_append, List.length_cons] at *
    omega

/-- The transition relation does not impose a cutoff. Thus all its bounds
hold also after a full word has crossed either stopping threshold. -/
inductive Run : Word d → Queue d → Option (Word d) → Prop where
  | root : Run [] [[]] none
  | ordinary {w a t c q} (s : Word d) (prior : Run w (a :: t) c)
      (live : a = [] ∨ t ≠ []) (odd : s.length % 2 = 1)
      (cancel : Cancel (t ++ children a s) q) (clean : (q.map site).Nodup) :
      Run (w ++ s) q c
  | contact {w a t q} (s : Word d) (prior : Run w (a :: t) none)
      (live : a = [] ∨ t ≠ []) (even : s.length % 2 = 0)
      (cancel : Cancel (t ++ children a s) q) (clean : (q.map site).Nodup) :
      Run (w ++ s) q (some a)

variable {w : Word d} {q : Queue d} {c : Option (Word d)}

theorem Run.clean (h : Run w q c) : (q.map site).Nodup := by
  cases h with
  | root => simp
  | ordinary _ _ _ _ _ h => exact h
  | contact _ _ _ _ _ h => exact h

theorem Run.size (h : Run w q c) :
    q.length ≤ w.length + 1 ∧ q.length % 2 = (if c.isSome then 0 else 1) := by
  induction h with
  | root => simp
  | ordinary s prior live odd cancel clean ih =>
    have hp := cancel.population
    have hl := cancel.sub.length_le
    simp only [children, List.length_map, List.length_append, List.length_cons] at *
    omega
  | contact s prior live even cancel clean ih =>
    have hp := cancel.population
    have hl := cancel.sub.length_le
    simp only [children, List.length_map, List.length_append, List.length_cons,
      Option.isSome_none, Option.isSome_some, Bool.false_eq_true, if_false, if_true] at *
    omega

/-- If two tokens survive, the first cannot have been the last appended
child. This is the FIFO property needed for a linear word. -/
theorem first_old {a b : Word d} {t u v : Queue d}
    (h : (a :: b :: t).Sublist (u ++ v)) (hv : v.length ≤ 1) : a ∈ u := by
  obtain ⟨l, r, e, hl, hr⟩ := List.sublist_append_iff.mp h
  cases l with
  | nil =>
    have er : a :: b :: t = r := e
    have := hr.length_le
    rw [← er] at this
    simp only [List.length_cons] at this
    omega
  | cons x xs =>
    simp only [List.cons_append, List.cons.injEq] at e
    exact hl.subset (by simp [e.1])

/-- The extra unit of slack for a head with another token behind it is
what prevents a chain of consecutive unit-cost pushes along one path. -/
def Depth (m : ℕ) (q : Queue d) : Prop :=
  (∀ a ∈ q, 2 * a.length ≤ m + 2) ∧
  (∀ a b t, q = a :: b :: t → 2 * a.length ≤ m + 1)

theorem Depth.push {m : ℕ} {a s : Word d} {t : Queue d}
    (old : Depth m (a :: t)) (live : a = [] ∨ t ≠ [])
    (positive : 0 < s.length) (sub : q.Sublist (t ++ children a s)) :
    Depth (m + s.length) q := by
  have head : 2 * a.length ≤ m + 1 := by
    rcases live with e | e
    · simp [e]
    · cases t with
      | nil => contradiction
      | cons b u => exact old.2 a b u rfl
  have ht : ∀ b ∈ t, 2 * b.length ≤ m + 2 :=
    fun b hb => old.1 b (List.mem_cons_of_mem _ hb)
  have hall : ∀ b ∈ q, 2 * b.length ≤ m + 3 := by
    intro b hb
    rcases List.mem_append.mp (sub.subset hb) with hb' | hb'
    · have := ht b hb'
      omega
    · obtain ⟨s', _, rfl⟩ := List.mem_map.mp hb'
      simp only [List.length_cons]
      omega
  constructor
  · intro b hb
    have := hall b hb
    omega
  · intro x y u e
    subst q
    by_cases small : s.length ≤ 1
    · have := ht x (first_old sub (by simpa [children] using small))
      omega
    · have := hall x (by simp)
      omega

/-- Genealogical bound until the contact. -/
theorem Run.odd_depth (h : Run w q c) (hc : c = none) : Depth w.length q := by
  induction h with
  | root => simp [Depth]
  | ordinary s prior live odd cancel clean ih =>
    rw [List.length_append]
    exact (ih hc).push live (by omega) cancel.sub
  | contact => contradiction

/-- After contact, only the saved parent's path matters. -/
theorem Run.contact_depth {a : Word d} (h : Run w q c) (hc : c = some a) :
    2 * a.length ≤ w.length + 2 := by
  induction h with
  | root => contradiction
  | ordinary s prior live odd cancel clean ih =>
    have := ih hc
    rw [List.length_append]
    omega
  | contact s prior live even cancel clean ih =>
    cases hc
    have := (prior.odd_depth rfl).1 _ (List.mem_cons_self ..)
    rw [List.length_append]
    omega

theorem coord_cons (i : Fin d) (s : Step d) (a : Word d) :
    coord i (s :: a) = delta i s + coord i a := by
  simp [coord]

theorem coord_append (i : Fin d) (s a : Word d) :
    coord i (s ++ a) = coord i s + coord i a := by
  simp [coord]

theorem total_append (i : Fin d) (t q : Queue d) :
    total i (t ++ q) = total i t + total i q := by
  simp [total]

theorem total_cons (i : Fin d) (a : Word d) (t : Queue d) :
    total i (a :: t) = coord i a + total i t := by
  simp [total]

theorem total_children (i : Fin d) (a s : Word d) :
    total i (children a s) = coord i s + (s.length : ℤ) * coord i a := by
  induction s with
  | nil => simp [total, children, coord]
  | cons x xs ih =>
    change total i ((x :: a) :: children a xs) = _
    rw [total_cons, coord_cons, ih, coord_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    omega

def saved (i : Fin d) : Option (Word d) → ℤ
  | none => 0
  | some a => coord i a

/-- A contact saves the missing copy of the parent coordinate. -/
theorem Run.parity (h : Run w q c) (i : Fin d) :
    (total i q + saved i c) % 2 = coord i w % 2 := by
  induction h with
  | root => simp [total, coord, saved]
  | @ordinary w a t c q s prior live odd cancel clean ih =>
    have hp := cancel.parity i
    rw [total_append, total_children] at hp
    rw [total_cons] at ih
    rw [coord_append]
    have hm := Int.mul_emod (s.length : ℤ) (coord i a) 2
    rw [show (s.length : ℤ) % 2 = 1 by omega, one_mul] at hm
    omega
  | @contact w a t q s prior live even cancel clean ih =>
    have hp := cancel.parity i
    rw [total_append, total_children] at hp
    rw [total_cons, saved] at ih
    rw [coord_append, saved]
    have hm := Int.mul_emod (s.length : ℤ) (coord i a) 2
    rw [show (s.length : ℤ) % 2 = 0 by omega, zero_mul] at hm
    omega

/-- Number of uses of an axis, ignoring signs. -/
def hits (i : Fin d) (w : Word d) : ℕ :=
  (w.map (fun s => if i = s.1 then 1 else 0)).sum

def axes (w : Word d) : Finset (Fin d) := Finset.univ.filter (fun i => 0 < hits i w)
def repeats (w : Word d) : ℕ := w.length - (axes w).card

theorem hits_cons (i : Fin d) (s : Step d) (a : Word d) :
    hits i (s :: a) = (if i = s.1 then 1 else 0) + hits i a := by
  simp [hits]

theorem hits_total (w : Word d) : ∑ i, hits i w = w.length := by
  induction w with
  | nil => simp [hits]
  | cons s w ih =>
    simp_rw [hits_cons]
    rw [Finset.sum_add_distrib, ih]
    simp [Nat.add_comm]

theorem axes_le_length (w : Word d) : (axes w).card ≤ w.length := by
  unfold axes
  rw [Finset.card_filter, ← hits_total w]
  apply Finset.sum_le_sum
  intro i _
  split <;> omega

theorem hits_parity (i : Fin d) (w : Word d) :
    coord i w % 2 = (hits i w : ℤ) % 2 := by
  induction w with
  | nil => simp [coord, hits]
  | cons s w ih =>
    rw [coord_cons, hits_cons]
    unfold delta
    split_ifs <;> omega

/-- All endpoints in pair order, before applying an arbitrary permutation. -/
def endpoints : Matching d → Queue d
  | [] => []
  | (a,b) :: ps => a :: b :: endpoints ps

def distance (a b : Word d) : ℕ := ∑ i, (coord i a - coord i b).natAbs

def axisCost (i : Fin d) : Matching d → ℕ
  | [] => 0
  | (a,b) :: ps => (coord i a - coord i b).natAbs + axisCost i ps

def cost : Matching d → ℕ
  | [] => 0
  | (a,b) :: ps => distance a b + cost ps

def capped (p : ℕ) : Matching d → ℕ
  | [] => 0
  | (a,b) :: ps => min p (distance a b) + capped p ps

theorem cost_sum (ps : Matching d) : ∑ i, axisCost i ps = cost ps := by
  induction ps with
  | nil => simp [axisCost, cost]
  | cons ab ps ih =>
    cases ab
    simp only [axisCost, cost, distance, Finset.sum_add_distrib, ih]

theorem capped_lower (p : ℕ) (ps : Matching d) : min p (cost ps) ≤ capped p ps := by
  induction ps with
  | nil => simp [cost, capped]
  | cons ab ps ih =>
    cases ab
    rw [cost, capped]
    omega

theorem no_cost_even {ps : Matching d} (i : Fin d) (h : axisCost i ps = 0) :
    total i (endpoints ps) % 2 = 0 := by
  induction ps with
  | nil => simp [endpoints, total]
  | cons ab ps ih =>
    obtain ⟨a,b⟩ := ab
    rw [axisCost] at h
    have := ih (by omega)
    rw [endpoints, total_cons, total_cons]
    omega

/-- Odd case marks any external partner. Even case marks exactly the
contact parent. The permutation allows every pairing of the remainder. -/
def Pairs (q : Queue d) (c : Option (Word d)) (a : Word d) (ps : Matching d) : Prop :=
  (c = none ∧ q.Perm (a :: endpoints ps)) ∨
  (c = some a ∧ q.Perm (endpoints ps))

variable {a : Word d} {ps : Matching d}

theorem Pairs.mark_depth (h : Pairs q c a ps) (run : Run w q c) :
    2 * a.length ≤ w.length + 2 := by
  rcases h with ⟨hn,perm⟩ | ⟨hs,_⟩
  · exact (run.odd_depth hn).1 a (perm.mem_iff.mpr (by simp))
  · exact run.contact_depth hs

theorem Pairs.parity (h : Pairs q c a ps) (run : Run w q c) (i : Fin d) :
    (coord i a + total i (endpoints ps)) % 2 = (hits i w : ℤ) % 2 := by
  have e := (run.parity i).trans (hits_parity i w)
  rcases h with ⟨rfl,perm⟩ | ⟨rfl,perm⟩
  · have eq : total i q = total i (a :: endpoints ps) := (perm.map (coord i)).sum_eq
    rw [eq, total_cons, saved, add_zero] at e
    exact e
  · have eq : total i q = total i (endpoints ps) := (perm.map (coord i)).sum_eq
    rw [eq, saved, add_comm] at e
    exact e

/-- An axis drawn just once must occur in the marked genealogy or across
at least one matched pair. This avoids choosing any decomposition into
individual off-path steps. -/
theorem Pairs.axis_bound (h : Pairs q c a ps) (run : Run w q c) (i : Fin d) :
    2 * (if 0 < hits i w then 1 else 0) ≤ hits i w + hits i a + axisCost i ps := by
  have hp := h.parity run i
  have ha := hits_parity i a
  by_cases hc : axisCost i ps = 0
  · have := no_cost_even i hc
    split <;> omega
  · split <;> omega

theorem Pairs.axes_bound (h : Pairs q c a ps) (run : Run w q c) :
    2 * (axes w).card ≤ w.length + a.length + cost ps := by
  have e := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.axis_bound run i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, hits_total,
    hits_total, cost_sum] at e
  unfold axes
  rw [Finset.card_filter]
  exact e

/-- Joint charge for repeats and the remaining Wick pairs. -/
theorem Pairs.length_bound (h : Pairs q c a ps) (run : Run w q c) :
    w.length ≤ 4 * repeats w + 2 * cost ps + 2 := by
  have := h.axes_bound run
  have := h.mark_depth run
  unfold repeats
  omega

/-- The linear stopping rule with each pair distance capped separately. -/
theorem discard (p : ℕ) (run : Run w q c) (h : Pairs q c a ps)
    (stop : p ≤ repeats w ∨ 4 * p ≤ w.length) :
    p ≤ repeats w + capped p ps := by
  have := h.length_bound run
  have := capped_lower p ps
  omega

/-- Terminal histories have no unpaired sites after removal of the mark. -/
theorem terminal (run : Run w q c) (h : Pairs q c a []) :
    w.length ≤ 4 * repeats w + 2 := by
  simpa [cost] using h.length_bound run

theorem distance_ne_zero (a b : Word d) (ne : site a ≠ site b) : 0 < distance a b := by
  by_contra! h
  have he : distance a b = 0 := Nat.eq_zero_of_le_zero h
  unfold distance at he
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp he
  apply ne
  funext i
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp (hz i (Finset.mem_univ _)))

theorem Pairs.distinct (h : Pairs q c a ps) (run : Run w q c) :
    ((endpoints ps).map site).Nodup := by
  rcases h with ⟨_,perm⟩ | ⟨_,perm⟩
  · have := (perm.map site).nodup_iff.mp run.clean
    exact (List.nodup_cons.mp this).2
  · exact (perm.map site).nodup_iff.mp run.clean

theorem positive_pairs (hd : ((endpoints ps).map site).Nodup) :
    ∀ ab ∈ ps, 0 < distance ab.1 ab.2 := by
  induction ps with
  | nil => simp
  | cons ab ps ih =>
    obtain ⟨a,b⟩ := ab
    simp only [endpoints, List.map_cons, List.nodup_cons, List.mem_cons,
      not_or] at hd
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact distance_ne_zero a b hd.1.1
    · exact ih hd.2.2 x hx

theorem Pairs.pair_cost (h : Pairs q c a ps) (run : Run w q c)
    {p : ℕ} (hp : 0 < p) (ab) (hab : ab ∈ ps) :
    1 ≤ min p (distance ab.1 ab.2) ∧ min p (distance ab.1 ab.2) ≤ p :=
  ⟨le_min hp (positive_pairs (h.distinct run) ab hab), min_le_left _ _⟩

theorem endpoints_length (ps : Matching d) : (endpoints ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons ab ps ih =>
    cases ab
    simp only [endpoints, List.length_cons, ih]
    omega

theorem Pairs.num_pairs (h : Pairs q c a ps) :
    q.length = 2 * ps.length + (if c.isSome then 0 else 1) := by
  rcases h with ⟨rfl,perm⟩ | ⟨rfl,perm⟩ <;>
    simp [perm.length_eq, endpoints_length]

/-- Every word consumes a unit of this increasing natural-valued rank.
The only possible word of length zero spends the contact. -/
def rank (w : Word d) (c : Option (Word d)) : ℕ := w.length + if c.isSome then 1 else 0

theorem ordinary_progress (s : Word d) (odd : s.length % 2 = 1) :
    rank w c < rank (w ++ s) c := by
  simp only [rank, List.length_append]
  omega

theorem contact_progress (s : Word d) :
    rank w none < rank (w ++ s) (some a) := by
  simp [rank]
  omega

/-- Last complete word can overshoot the stopping threshold. -/
theorem overshoot {p : ℕ} {s : Word d} (before : w.length < 4 * p)
    (degree : s.length ≤ 2 * p + 1) (run : Run (w ++ s) q c) :
    (w ++ s).length ≤ 6 * p ∧ q.length ≤ 6 * p + 1 ∧ rank (w ++ s) c ≤ 6 * p + 1 := by
  have h := run.size.1
  simp only [rank, List.length_append] at *
  split <;> omega

/-! ## Counting Wick pairings

A pairing is an unordered set of unordered pairs. On a clean queue no
endpoint occurs twice. Enumerate by pairing the first token with a single
choice from the tail, then recurse on the queue with both erased.
-/

abbrev Edges (d : ℕ) := Finset (Finset (Word d))

def edges : Matching d → Edges d
  | [] => ∅
  | (a,b) :: ps => insert {a,b} (edges ps)

def pairings : ℕ → Queue d → Finset (Edges d)
  | 0, [] => {∅}
  | 0, _ :: _ => ∅
  | _+1, [] => ∅
  | k+1, a :: t => t.toFinset.biUnion fun b =>
      (pairings k (t.erase b)).image (fun es => insert {a,b} es)

def oddPairings (k : ℕ) (q : Queue d) : Finset (Word d × Edges d) :=
  q.toFinset.biUnion fun a => (pairings k (q.erase a)).image (fun es => (a,es))

theorem split_pair (ha : a ∈ endpoints ps) :
    ∃ b rs, (endpoints ps).Perm (a :: b :: endpoints rs) ∧
      edges ps = insert {a,b} (edges rs) ∧ ps.length = rs.length + 1 := by
  induction ps with
  | nil => simp [endpoints] at ha
  | cons xy ps ih =>
    obtain ⟨x,y⟩ := xy
    rw [endpoints, List.mem_cons, List.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · exact ⟨y,ps,List.Perm.refl _,rfl,rfl⟩
    · refine ⟨x,ps,List.Perm.swap .., ?_, rfl⟩
      rw [edges, Finset.pair_comm]
    · obtain ⟨b,rs,e,key,len⟩ := ih ha
      refine ⟨b, (x,y) :: rs, ?_, ?_, by simp [len]⟩
      · rw [endpoints, endpoints]
        refine ((e.cons y).cons x).trans ?_
        exact ((List.Perm.swap ..).cons x).trans ((List.Perm.swap ..).trans
          (((List.Perm.swap ..).cons x).cons a |>.trans ((List.Perm.swap ..).cons a)))
      · rw [edges, key, edges, Finset.insert_comm]

theorem pairings_complete {k : ℕ} (len : ps.length = k) (perm : q.Perm (endpoints ps)) :
    edges ps ∈ pairings k q := by
  induction k generalizing q ps with
  | zero =>
    have := List.length_eq_zero_iff.mp len
    subst ps
    rw [perm.eq_nil]
    simp [pairings, edges]
  | succ k ih =>
    cases q with
    | nil =>
      have := perm.length_eq
      rw [endpoints_length, len, List.length_nil] at this
      omega
    | cons a t =>
      obtain ⟨b,rs,e,key,l⟩ := split_pair (perm.mem_iff.mp (List.mem_cons_self ..))
      have ht := (perm.trans e).cons_inv
      have hb := ht.mem_iff.mpr (List.mem_cons_self ..)
      have hr := ((List.perm_cons_erase hb).symm.trans ht).cons_inv
      rw [pairings, key]
      exact Finset.mem_biUnion.mpr ⟨b, List.mem_toFinset.mpr hb,
        Finset.mem_image.mpr ⟨edges rs, ih (by omega) hr, rfl⟩⟩

theorem Pairs.enumerated (h : Pairs q c a ps) :
    (c = none ∧ (a, edges ps) ∈ oddPairings ps.length q) ∨
    (c = some a ∧ edges ps ∈ pairings ps.length q) := by
  rcases h with ⟨hn,perm⟩ | ⟨hs,perm⟩
  · have ha := perm.mem_iff.mpr (List.mem_cons_self ..)
    have hr := ((List.perm_cons_erase ha).symm.trans perm).cons_inv
    exact Or.inl ⟨hn, Finset.mem_biUnion.mpr ⟨a, List.mem_toFinset.mpr ha,
      Finset.mem_image.mpr ⟨edges ps, pairings_complete rfl hr, rfl⟩⟩⟩
  · exact Or.inr ⟨hs, pairings_complete rfl perm⟩

theorem choices_bound {α : Type} [DecidableEq α] (f : Word d → Finset α)
    {N C : ℕ} (pop : q.length ≤ N) (bound : ∀ b, (f b).card ≤ C) :
    (q.toFinset.biUnion f).card ≤ N * C := by
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _b ∈ q.toFinset, C := Finset.sum_le_sum (fun b _ => bound b)
    _ = q.toFinset.card * C := Finset.sum_const_nat (fun _ _ => rfl)
    _ ≤ N * C := Nat.mul_le_mul_right _ (q.toFinset_card_le.trans pop)

theorem pairings_bound (k : ℕ) {N : ℕ} (pop : q.length ≤ N) :
    (pairings k q).card ≤ N ^ k := by
  induction k generalizing q with
  | zero => cases q <;> simp [pairings]
  | succ k ih =>
    cases q with
    | nil => simp [pairings]
    | cons a t =>
      have ht : t.length ≤ N := by simp only [List.length_cons] at pop; omega
      rw [pairings, pow_succ']
      apply choices_bound _ ht
      intro b
      exact Finset.card_image_le.trans (ih ((List.erase_sublist (a := b)).length_le.trans ht))

theorem oddPairings_bound (k : ℕ) {N : ℕ} (pop : q.length ≤ N) :
    (oddPairings k q).card ≤ N ^ (k+1) := by
  rw [oddPairings, pow_succ']
  apply choices_bound _ pop
  intro b
  exact Finset.card_image_le.trans
    (pairings_bound k ((List.erase_sublist (a := b)).length_le.trans pop))

/-! ## The constant and linear terminal terms -/

/-- Once the root has been processed, no active token has an empty
genealogy and the population is at most the number of letters drawn. -/
def PastRoot (w : Word d) (q : Queue d) (c : Option (Word d)) : Prop :=
  (w = [] ∧ q = [[]] ∧ c = none) ∨ (q.length ≤ w.length ∧ [] ∉ q)

theorem PastRoot.push {t : Queue d} {s : Word d} {c' : Option (Word d)}
    (prior : PastRoot w (a :: t) c) (cancel : Cancel (t ++ children a s) q) :
    PastRoot (w ++ s) q c' := by
  have inv : t.length ≤ w.length ∧ [] ∉ t := by
    rcases prior with ⟨_,e,_⟩ | ⟨l,ne⟩
    · cases e
      simp
    · simp only [List.length_cons, List.mem_cons, not_or] at l ne
      exact ⟨by omega, ne.2⟩
  right
  constructor
  · have := cancel.sub.length_le
    simp only [List.length_append, children, List.length_map] at *
    omega
  · intro hm
    rcases List.mem_append.mp (cancel.sub.subset hm) with ht | hc
    · exact inv.2 ht
    · simp [children] at hc

theorem Run.past_root (run : Run w q c) : PastRoot w q c := by
  induction run with
  | root => exact Or.inl ⟨rfl,rfl,rfl⟩
  | ordinary _ _ _ _ cancel _ ih => exact ih.push cancel
  | contact _ _ _ _ cancel _ ih => exact ih.push cancel

theorem Run.odd_live {t : Queue d} (prior : Run w (a :: t) none)
    (live : a = [] ∨ t ≠ []) : (w = [] ∧ a = [] ∧ t = []) ∨ 3 ≤ w.length := by
  rcases prior.past_root with ⟨hw,hq,_⟩ | ⟨l,ne⟩
  · left
    exact ⟨hw, (List.cons.inj hq).1, (List.cons.inj hq).2⟩
  · right
    have := prior.size.2
    have ht : 0 < t.length :=
      List.length_pos_iff.mpr (live.resolve_left (by rintro rfl; simp at ne))
    simp only [List.length_cons, Option.isSome_none, Bool.false_eq_true, if_false] at *
    omega

theorem Run.short_odd (run : Run w q none) (hl : w.length ≤ 2) :
    (w = [] ∧ q = [[]]) ∨ (w.length = 1 ∧ q = [w]) := by
  cases run with
  | root => exact Or.inl ⟨rfl,rfl⟩
  | @ordinary w a t _ q s prior live odd cancel clean =>
    rw [List.length_append] at hl
    rcases prior.odd_live live with ⟨rfl,rfl,rfl⟩ | big
    · have hlen : s.length = 1 := by simp at hl; omega
      right
      rw [List.nil_append]
      refine ⟨hlen, ?_⟩
      cases s with
      | nil => contradiction
      | cons x xs =>
        have ex : xs = [] := by simpa using hlen
        subst xs
        apply cancel.sub.eq_of_length_le
        have h := cancel.population
        change q.length % 2 = 1 at h
        change 1 ≤ q.length
        omega
    · omega

theorem Run.short_contact (run : Run w q c) (hs : c = some a) (hl : w.length ≤ 2) :
    a = [] := by
  induction run with
  | root => contradiction
  | ordinary s prior live odd cancel clean ih =>
    rw [List.length_append] at hl
    exact ih hs (by omega)
  | contact s prior live even cancel clean ih =>
    cases hs
    rw [List.length_append] at hl
    rcases prior.odd_live live with h | h
    · exact h.2.1
    · omega

/-- Apart from the unexpanded root, only the first linear word and
the first constant contact are terminals without repeated axes. -/
theorem terminal_zero (run : Run w q c) (h : Pairs q c a [])
    (expanded : w ≠ [] ∨ c ≠ none) (fresh : repeats w = 0) :
    (c = none ∧ w.length = 1 ∧ q = [w]) ∨
    (c = some [] ∧ w = [] ∧ q = []) := by
  have hl := terminal run h
  have hm := h.axes_bound run
  rw [cost] at hm
  have hs : w.length ≤ 2 := by omega
  rcases h with ⟨rfl,_⟩ | ⟨rfl,perm⟩
  · left
    refine ⟨rfl, ?_⟩
    rcases run.short_odd hs with ⟨hw,_⟩ | eq
    · simp [hw] at expanded
    · exact eq
  · right
    have ha := run.short_contact rfl hs
    subst a
    refine ⟨rfl, List.length_eq_zero_iff.mp ?_, perm.eq_nil⟩
    unfold repeats at fresh
    simp only [List.length_nil] at hm
    omega

/-! ## Patterns up to axis names

A representative index serves as an abstract axis name. Exactly r indices
are not representatives. Each stores a pointer to a representative. We
overcount by allowing arbitrary pointer targets and arbitrary word cuts.
-/

def direction (w : Word d) (i : Fin w.length) := (w.get i).1

theorem hits_pos (w : Word d) (i : Fin d) :
    0 < hits i w ↔ ∃ z ∈ w, z.1 = i := by
  induction w with
  | nil => simp [hits]
  | cons s w ih =>
    rw [hits_cons]
    by_cases e : i = s.1
    · simp [e]
    · simp [e, ih, Ne.symm e]

theorem axes_eq_image (w : Word d) :
    axes w = Finset.univ.image (direction w) := by
  ext i
  simp only [axes, Finset.mem_filter, Finset.mem_univ, true_and, hits_pos,
    Finset.mem_image, direction]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hz
    exact ⟨j,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨w.get j,List.get_mem ..,rfl⟩

variable {m r : ℕ}

def extendPointers (s : Finset (Fin m)) (p : s → Fin m) (i : Fin m) : Fin m :=
  if hi : i ∈ s then p ⟨i,hi⟩ else i

def pointers (m r : ℕ) : Finset (Fin m → Fin m) :=
  (Finset.univ.powersetCard r).biUnion fun s =>
    Finset.univ.image (extendPointers s)

theorem pointers_bound (m r : ℕ) : (pointers m r).card ≤ 2 ^ m * m ^ r := by
  unfold pointers
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _s ∈ (Finset.univ : Finset (Fin m)).powersetCard r, m ^ r := by
      apply Finset.sum_le_sum
      intro s hs
      refine Finset.card_image_le.trans ?_
      have hc := (Finset.mem_powersetCard.mp hs).2
      simp [Fintype.card_pi, hc]
    _ = m.choose r * m ^ r := by
      rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_powersetCard]
      simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.choose_le_two_pow m r)

theorem pointers_complete (w : Word d) (hm : 0 < w.length) :
    ∃ f ∈ pointers w.length (repeats w),
      ∀ i j, f i = f j ↔ direction w i = direction w j := by
  letI : Nonempty (Fin w.length) := ⟨⟨0,hm⟩⟩
  let f := fun i => Function.invFun (direction w) (direction w i)
  have read (i) : direction w (f i) = direction w i :=
    Function.invFun_eq (f := direction w) ⟨i,rfl⟩
  let fixed := Finset.univ.filter (fun i => f i = i)
  have hc : fixed.card = (axes w).card := by
    rw [axes_eq_image]
    apply Finset.card_bij (fun i _ => direction w i)
    · exact fun i _ => Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    · intro i hi j hj e
      have ei := (Finset.mem_filter.mp hi).2
      have ej := (Finset.mem_filter.mp hj).2
      exact ei.symm.trans ((congrArg (Function.invFun (direction w)) e).trans ej)
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      refine ⟨f i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,read i⟩
      exact congrArg (Function.invFun (direction w)) (read i)
  refine ⟨f,?_,?_⟩
  · apply Finset.mem_biUnion.mpr
    refine ⟨fixedᶜ,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,?_⟩
    · rw [Finset.card_compl, Fintype.card_fin, hc]
      rfl
    · apply Finset.mem_image.mpr
      refine ⟨fun i => f i.1, Finset.mem_univ _, ?_⟩
      funext i
      unfold extendPointers
      split
      · rfl
      · next h =>
        have hi : i ∈ fixed := by simpa using h
        exact (Finset.mem_filter.mp hi).2.symm
  · intro i j
    constructor
    · intro e
      exact (read i).symm.trans ((congrArg (direction w) e).trans (read j))
    · exact fun e => congrArg (Function.invFun (direction w)) e

/-- Sign bits, cuts after nonempty words, and an optional contact at a
letter boundary, with one bit to distinguish a zero word. -/
abbrev Metadata (m : ℕ) :=
  (Fin m → Bool) × (Fin m → Bool) × Option (Fin (m+1) × Bool)

def patterns (m r : ℕ) := (pointers m r) ×ˢ (Finset.univ : Finset (Metadata m))

theorem patterns_complete (w : Word d) (hm : 0 < w.length)
    (cuts : Fin w.length → Bool) (contact : Option (Fin (w.length+1) × Bool)) :
    ∃ f, (f,(fun i => (w.get i).2),cuts,contact) ∈ patterns w.length (repeats w) ∧
      ∀ i j, f i = f j ↔ direction w i = direction w j := by
  obtain ⟨f,mem,e⟩ := pointers_complete w hm
  exact ⟨f,Finset.mem_product.mpr ⟨mem,Finset.mem_univ _⟩,e⟩

theorem patterns_bound (hm : 0 < m) (r : ℕ) :
    (patterns m r).card ≤ 40 ^ m * m ^ r := by
  have hc : (m + 1) * 2 + 1 ≤ 5 ^ m := by
    induction m with
    | zero => contradiction
    | succ n ih =>
      cases n with
      | zero => decide
      | succ k =>
        have := ih (by omega)
        rw [pow_succ]
        omega
  have hd : Fintype.card (Metadata m) ≤ 2 ^ m * (2 ^ m * 5 ^ m) := by
    simp only [Metadata, Fintype.card_prod, Fintype.card_option, Fintype.card_pi,
      Fintype.card_bool, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)
  rw [patterns, Finset.card_product, Finset.card_univ]
  refine (Nat.mul_le_mul (pointers_bound m r) hd).trans ?_
  rw [show (40 : ℕ) = 2 * (2 * (2 * 5)) by decide, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
  exact le_of_eq (by ac_rfl)

/-- Capped distances in the indexing used by the product estimate. -/
def ell (p : ℕ) (ps : Matching d) (i : Fin ps.length) :=
  min p (distance (ps.get i).1 (ps.get i).2)

theorem sum_ell (p : ℕ) (ps : Matching d) : ∑ i, ell p ps i = capped p ps := by
  induction ps with
  | nil => simp [capped]
  | cons ab ps ih =>
    obtain ⟨x,y⟩ := ab
    refine (Fin.sum_univ_succ (n := ps.length) (ell p ((x,y)::ps))).trans ?_
    exact congrArg (min p (distance x y) + ·) ih

theorem matching_inputs {p : ℕ} (hp : 0 < p) (run : Run w q c) (h : Pairs q c a ps)
    (stop : p ≤ repeats w ∨ 4 * p ≤ w.length) :
    (∀ i ∈ Finset.univ, 1 ≤ ell p ps i ∧ ell p ps i ≤ p) ∧
    p ≤ repeats w + ∑ i, ell p ps i := by
  rw [sum_ell]
  exact ⟨fun i _ => h.pair_cost run hp _ (ps.get_mem i),discard p run h stop⟩

/-! ## Invariance under injective axis naming -/

variable {D : ℕ}

theorem axis_namings (b d : ℕ) :
    Fintype.card (Fin b ↪ Fin d) = d.descFactorial b := by simp

def rename (g : Fin d ↪ Fin D) (w : Word d) : Word D :=
  w.map (fun s => (g s.1, s.2))

@[simp] theorem rename_length (g : Fin d ↪ Fin D) (w : Word d) :
    (rename g w).length = w.length := by simp [rename]

theorem rename_axes (g : Fin d ↪ Fin D) (w : Word d) :
    axes (rename g w) = (axes w).image g := by
  ext i
  simp only [axes, Finset.mem_filter, Finset.mem_univ, true_and, hits_pos,
    Finset.mem_image, rename, List.mem_map]
  constructor
  · rintro ⟨_, ⟨x,hx,rfl⟩, rfl⟩
    exact ⟨x.1,⟨x,hx,rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,rfl⟩

theorem rename_repeats (g : Fin d ↪ Fin D) (w : Word d) :
    repeats (rename g w) = repeats w := by
  rw [repeats, rename_length, rename_axes, Finset.card_image_of_injective _ g.injective]
  rfl

theorem rename_coord (g : Fin d ↪ Fin D) (i : Fin d) (w : Word d) :
    coord (g i) (rename g w) = coord i w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    change coord (g i) ((g s.1,s.2) :: rename g w) = _
    rw [coord_cons, coord_cons, ih]
    simp [delta, g.injective.eq_iff]

theorem outside_coord (g : Fin d ↪ Fin D) (i : Fin D)
    (hi : ∀ j, i ≠ g j) (w : Word d) : coord i (rename g w) = 0 := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    change coord i ((g s.1,s.2) :: rename g w) = _
    rw [coord_cons, ih]
    simp [delta, hi]

theorem rename_site (g : Fin d ↪ Fin D) (a b : Word d) :
    site (rename g a) = site (rename g b) ↔ site a = site b := by
  constructor
  · intro h
    funext i
    simpa only [site, rename_coord] using congrFun h (g i)
  · intro h
    funext i
    by_cases hi : ∃ j, i = g j
    · obtain ⟨j,rfl⟩ := hi
      simpa only [site, rename_coord] using congrFun h j
    · simp [site, outside_coord g i (not_exists.mp hi)]

theorem rename_clean (g : Fin d ↪ Fin D) (h : (q.map site).Nodup) :
    ((q.map (rename g)).map site).Nodup := by
  induction q with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.map_cons, List.map_cons, List.nodup_cons]
    refine ⟨?_,ih h.2⟩
    intro hm
    obtain ⟨_,hx,he⟩ := List.mem_map.mp hm
    obtain ⟨x,hxt,rfl⟩ := List.mem_map.mp hx
    exact h.1 (List.mem_map.mpr ⟨x,hxt,(rename_site g x a).mp he⟩)

theorem Cancel.rename_all {t : Queue d} (h : Cancel t q) (g : Fin d ↪ Fin D) :
    Cancel (t.map (rename g)) (q.map (rename g)) := by
  induction h with
  | done => exact .done _
  | pair u v w a b he _ ih =>
    simp only [List.map_append, List.map_cons] at ih ⊢
    exact .pair _ _ _ _ _ ((rename_site g a b).mpr he) ih

theorem rename_append (g : Fin d ↪ Fin D) (w s : Word d) :
    rename g (w ++ s) = rename g w ++ rename g s := List.map_append

theorem rename_children (g : Fin d ↪ Fin D) (a s : Word d) :
    (children a s).map (rename g) = children (rename g a) (rename g s) := by
  simp [children, rename, List.map_map, Function.comp_def]

theorem Run.rename_all (run : Run w q c) (g : Fin d ↪ Fin D) :
    Run (rename g w) (q.map (rename g)) (c.map (rename g)) := by
  induction run with
  | root => exact .root
  | @ordinary w a t c q s prior live odd cancel clean ih =>
    have cc := cancel.rename_all g
    rw [List.map_append, rename_children] at cc
    rw [rename_append]
    refine .ordinary (rename g s) ih ?_ (by simpa using odd) cc (rename_clean g clean)
    simpa [rename] using live
  | @contact w a t q s prior live even cancel clean ih =>
    have cc := cancel.rename_all g
    rw [List.map_append, rename_children] at cc
    rw [rename_append]
    refine .contact (rename g s) ih ?_ (by simpa using even) cc (rename_clean g clean)
    simpa [rename] using live

theorem rename_distance (g : Fin d ↪ Fin D) (a b : Word d) :
    distance (rename g a) (rename g b) = distance a b := by
  let f := fun i => (coord i (rename g a) - coord i (rename g b)).natAbs
  have eq : ∑ i ∈ Finset.univ.image g, f i = ∑ i, f i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hg : ∀ j, i ≠ g j := by
      intro j e
      exact hi (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e.symm⟩)
    simp [f, outside_coord g i hg]
  rw [Finset.sum_image g.injective.injOn] at eq
  simpa only [distance, f, rename_coord] using eq.symm

def renamePairs (g : Fin d ↪ Fin D) (ps : Matching d) : Matching D :=
  ps.map (fun ab => (rename g ab.1, rename g ab.2))

theorem rename_endpoints (g : Fin d ↪ Fin D) (ps : Matching d) :
    endpoints (renamePairs g ps) = (endpoints ps).map (rename g) := by
  induction ps with
  | nil => rfl
  | cons ab ps ih =>
    cases ab
    simp only [renamePairs, List.map_cons, endpoints] at ih ⊢
    rw [ih]

theorem Pairs.rename_all (h : Pairs q c a ps) (g : Fin d ↪ Fin D) :
    Pairs (q.map (rename g)) (c.map (rename g)) (rename g a) (renamePairs g ps) := by
  unfold Pairs
  rw [rename_endpoints]
  rcases h with ⟨rfl,perm⟩ | ⟨rfl,perm⟩
  · exact Or.inl ⟨rfl,perm.map _⟩
  · exact Or.inr ⟨rfl,perm.map _⟩

theorem rename_capped (g : Fin d ↪ Fin D) (p : ℕ) (ps : Matching d) :
    capped p (renamePairs g ps) = capped p ps := by
  induction ps with
  | nil => rfl
  | cons ab ps ih =>
    cases ab
    simp only [renamePairs, List.map_cons, capped, rename_distance] at ih ⊢
    rw [ih]

end HighD.History
