module

public import TwoContractingMaps.Coding
public import TwoContractingMaps.Seeds

@[expose] public section

open Set Function Filter Topology

namespace TwoContractingMaps

theorem polish_code : PolishSpace Code := by
  let := isClosed_cantorSet.polishSpace
  exact cantorSetHomeomorphNatToBool.symm.isClosedEmbedding.polishSpace

def shift (n : ℕ) (a : Code) : Code := fun k => a (k+n)

theorem measurable_shift_image {A : Set Code} (ha : MeasurableSet A) (n : ℕ) :
    MeasurableSet (shift n '' A) := by
  induction n with
  | zero =>
    have e : shift 0 = id := by ext; simp [shift]
    rwa [e,image_id]
  | succ n ih =>
    have e : shift (n+1) '' A = ⋃ b : Bool, push b ⁻¹' (shift n '' A) := by
      ext x
      constructor
      · rintro ⟨a,ha,rfl⟩
        refine mem_iUnion.mpr ⟨shift n a 0,a,ha,?_⟩
        have h : shift (n+1) a = drop (shift n a) := by
          funext k
          simp only [shift,drop]
          congr 1
          omega
        rw [h,push_drop]
      · intro hx
        obtain ⟨b,a,ha,h⟩ := mem_iUnion.mp hx
        refine ⟨a,ha,?_⟩
        funext k
        have t := congrFun h (k+1)
        change a (k+1+n) = x k at t
        change a (k+(n+1)) = x k
        rwa [show k+(n+1) = k+1+n by omega]
    rw [e]
    exact MeasurableSet.iUnion fun b => (continuous_push b).measurable ih

def sat (A : Set Code) : Set Code := {a | ∃ b ∈ A, Tail a b}

theorem measurable_sat {A : Set Code} (ha : MeasurableSet A) : MeasurableSet (sat A) := by
  have e : sat A = ⋃ i : ℕ, ⋃ j : ℕ, shift i ⁻¹' (shift j '' A) := by
    ext a
    constructor
    · rintro ⟨b,hb,i,j,h⟩
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,b,hb,(funext h).symm⟩⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      obtain ⟨j,b,hb,e⟩ := mem_iUnion.mp hi
      exact ⟨b,hb,i,j,congrFun e.symm⟩
  rw [e]
  have hc (i : ℕ) : Continuous (shift i) := continuous_pi fun _ => continuous_apply _
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    (hc i).measurable (measurable_shift_image ha j)

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

theorem coding_of_bijective {π : Code → X} (hc : Continuous π) {D : Set Code}
    (hd : MeasurableSet D) (hi : InjOn π D) (hs : ∀ x, ∃ a ∈ D, π a = x)
    (ht : ∀ a ∈ D, ∀ b, Tail b a → b ∈ D) : Nonempty (Coding X) := by
  let := polish_code
  choose s hmem hright using hs
  have hr : range s = D := by
    ext a
    constructor
    · rintro ⟨x,rfl⟩
      exact hmem x
    · intro ha
      exact ⟨π a, hi (hmem _) ha (hright _)⟩
  have hm : Measurable s := by
    intro U hu
    have e : s ⁻¹' U = π '' (D ∩ U) := by
      ext x
      constructor
      · intro hx
        exact ⟨s x,⟨hmem x,hx⟩,hright x⟩
      · rintro ⟨a,⟨ha,hau⟩,rfl⟩
        rw [mem_preimage,hi (hmem (π a)) ha (hright _)]
        exact hau
    rw [e]
    exact (hd.inter hu).image_of_measurable_injOn hc.measurable (hi.mono inter_subset_left)
  refine ⟨π,s,hc,hm,hright,?_,?_⟩
  · intro b x
    rw [hr]
    exact ht _ (hmem x) _ ⟨1,0,fun _ => rfl⟩
  · intro x
    rw [hr]
    exact ht _ (hmem x) _ ⟨0,1,fun _ => rfl⟩

end TwoContractingMaps
