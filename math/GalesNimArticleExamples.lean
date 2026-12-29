module
public import GalesNimDamCountRatio
public import GalesNimDamRootArea
public import GalesNimDamStairs
public import GalesNimThresholdSectionBoundary
public import GalesNimSharpRank

@[expose] public section
namespace GalesNim.Threshold.Dam
open Finset

/-- Exact parity formula at surplus one, including c above the tabulated range. -/
theorem xor_triple (m n c : ℕ) :
    RootArea.actual 1 m n c = 1 + (m%2 ^^^ (2*(n%2)) ^^^ (3*(c%2))) := by
  have copies (i k : ℕ) : heapXor (List.replicate k i) = i*(k%2) := by
    induction k with
    | zero => simp [heapXor]
    | succ k ih =>
      rw [List.replicate_succ,heapXor,ih]
      by_cases a : k%2=0
      · rw [a,show (k+1)%2=1 by omega]; simp
      · rw [show k%2=1 by omega,show (k+1)%2=0 by omega]; simp
  have cat (X Y : List ℕ) : heapXor (X++Y) = heapXor X ^^^ heapXor Y := by
    induction X with
    | nil => simp [heapXor]
    | cons x X ih => rw [List.cons_append,heapXor,heapXor,ih,Nat.xor_assoc]
  unfold RootArea.actual
  rw [grundy_last_deletion _ _ (by rw [board_positive,RootArea.size]; omega)]
  simp [shiftHeaps,board,RootArea.shape,List.map_replicate,heapXor,cat,copies,Nat.xor_assoc]

private theorem firstSum_eq (f : ℕ → ℕ) (n : ℕ) :
    firstSum f n = ∑ i ∈ Icc 1 n, f i := by
  induction n with
  | zero => simp [firstSum]
  | succ n ih =>
    have eq : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext i
      simp only [mem_insert,mem_Icc]
      omega
    rw [eq,sum_insert (by simp),firstSum,ih,Nat.add_comm]

/-- Recursive weighted count of subdiagrams with bounded parts. -/
def enumerateWeight : List ℕ → ℕ → (ℕ → ℕ) → ℕ
  | [], _, w => w 0
  | x::X, b, w => w 0 + firstSum (fun i => enumerateWeight X i (fun l => w (l+1))) (min x b)

def family (X : List ℕ) (b : ℕ) := (diagrams X).filter fun Y => ∀ y ∈ Y, y ≤ b

private theorem family_cons (i x b : ℕ) (Y X : List ℕ) :
    i::Y ∈ family (x::X) b ↔ i ∈ Icc 1 (min x b) ∧ Y ∈ family X i := by
  simp only [family,mem_filter,diagrams,mem_shapes,List.length_cons,Nat.succ_le_succ_iff,
    Valid, List.forall_mem_cons, fits, List.pairwise_cons, ge_iff_le,mem_Icc,le_min_iff]
  constructor
  · rintro ⟨⟨⟨⟨pi,vy⟩,ix,f⟩,⟨iy,sy⟩,len⟩,ib,_⟩
    exact ⟨⟨pi,ix,ib⟩,⟨⟨vy,f⟩,sy,len⟩,iy⟩
  · rintro ⟨⟨pi,ix,ib⟩,⟨⟨vy,f⟩,sy,len⟩,iy⟩
    exact ⟨⟨⟨⟨pi,vy⟩,ix,f⟩,⟨iy,sy⟩,len⟩,ib,fun y hy => (iy y hy).trans ib⟩

theorem enumerate_correct (X : List ℕ) (b : ℕ) (w : ℕ → ℕ) :
    enumerateWeight X b w = ∑ Y ∈ family X b, w Y.length := by
  induction X generalizing b w with
  | nil =>
    have e : family [] b = {[]} := by
      ext Y
      simp only [family,mem_filter,diagrams,mem_shapes,List.length_nil,mem_singleton]
      constructor
      · intro a
        exact List.length_eq_zero_iff.mp (by omega)
      · rintro rfl
        simp [Valid,fits]
    simp [enumerateWeight,e]
  | cons x X ih =>
    have mem : [] ∈ family (x::X) b := by simp [family,empty_mem_diagrams]
    rw [enumerateWeight,firstSum_eq,←add_sum_erase _ _ mem]
    refine congrArg (w 0 + ·) ?_
    simp_rw [ih]
    rw [sum_sigma' (Icc 1 (min x b)) (family X) (fun _ Y => w (Y.length+1))]
    apply sum_bij (fun p _ => p.1::p.2)
    · intro p hp
      rw [mem_erase,family_cons]
      exact ⟨List.cons_ne_nil _ _,mem_sigma.mp hp⟩
    · intro p _ q _ h
      cases p; cases q; simp at h; simp [h]
    · intro Y hy
      obtain ⟨ne,h⟩ := mem_erase.mp hy
      cases Y with
      | nil => contradiction
      | cons i Y =>
        exact ⟨⟨i,Y⟩,mem_sigma.mpr ((family_cons _ _ _ _ _).mp h),rfl⟩
    · intros; rfl

private theorem bounded_count (x : ℕ) (X : List ℕ) (w : ℕ → ℕ) :
    enumerateWeight (x::X) x w = ∑ Y ∈ diagrams (x::X), w Y.length := by
  rw [enumerate_correct]
  have eq : family (x::X) x = diagrams (x::X) := by
    apply filter_true_of_mem
    intro Y hy
    have h := mem_shapes.mp hy
    cases Y with
    | nil => simp
    | cons y Y =>
      have fit : y ≤ x ∧ fits Y X := h.1.2
      have all := List.pairwise_cons.mp h.2.1
      simp only [List.forall_mem_cons]
      exact ⟨fit.1,fun z hz => (all.1 z hz).trans fit.1⟩
  rw [eq]

private theorem cert (x H Q count weight : ℕ) (X : List ℕ)
    (room : (x::X).length ≤ H)
    (hc : enumerateWeight (x::X) x (fun _ => 1) = count)
    (hw : enumerateWeight (x::X) x (fun i => i) = weight) :
    (diagrams (x::X)).card = count ∧
    (table (x::X) H H Q).card + weight * Q = count * (H+1) * Q := by
  rw [bounded_count] at hc hw
  simp only [sum_const,nsmul_eq_mul,mul_one] at hc
  refine ⟨hc,?_⟩
  rw [←hc,←hw]
  exact full_cost Q room

theorem benchmark_counts :
    let X : List ℕ := [6,5,4,3,2,1]
    let Y : List ℕ := [7,6,5,4,3,2,1]
    (diagrams X).card = 429 ∧
    (∀ H, 6 ≤ H → (table X H H 16).card + 32032 = 429*(H+1)*16) ∧
    (table X 80 80 16).card = 523952 ∧ (table Y 8 8 20).card = 97240 ∧
    Star 21 6 16 6 = 79 ∧ Work.shift 79 2048 = 1968 ∧ 2*429*16=13728 := by
  intro X Y
  have f (H : ℕ) (le : 6 ≤ H) :=
    cert 6 H 16 429 2002 [5,4,3,2,1] le (by decide +kernel) (by decide +kernel)
  have g := cert 7 8 20 1430 8008 [6,5,4,3,2,1] (by decide) (by decide +kernel) (by decide +kernel)
  exact ⟨(f 80 (by decide)).1,fun H h => (f H h).2,
    Nat.add_right_cancel (show (table X 80 80 16).card + 32032 = 523952 + 32032 from (f 80 (by decide)).2),
    Nat.add_right_cancel (show (table Y 8 8 20).card + 160160 = 97240 + 160160 from g.2),rfl,by decide,rfl⟩

/-- Each sorted positive row has exactly its length many live thresholds. -/
theorem live_sample_count :
    ((diagrams [7,7,7,7,7,7,7,7]).sigma fun xs => Finset.range xs.length).card = 45045 := by
  rw [Finset.card_sigma]
  simp only [Finset.card_range]
  have e := bounded_count 7 [7,7,7,7,7,7,7] (fun i => i)
  exact e.symm.trans (by decide +kernel)
end GalesNim.Threshold.Dam
