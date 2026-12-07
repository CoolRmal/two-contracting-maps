module

public import TwoContractingMaps.Basic

@[expose] public section

open Set Function Filter Topology

namespace TwoContractingMaps

/-- Tail equivalence, allowing the two starting positions to differ. -/
def Tail (a b : Code) : Prop := ∃ i j : ℕ, ∀ n : ℕ, a (n + i) = b (n + j)

theorem Tail.refl (a : Code) : Tail a a := ⟨0, 0, fun _ => rfl⟩

theorem Tail.symm {a b : Code} (h : Tail a b) : Tail b a := by
  obtain ⟨i,j,h⟩ := h
  exact ⟨j,i,fun n => (h n).symm⟩

theorem Tail.trans {a b c : Code} (h : Tail a b) (g : Tail b c) : Tail a c := by
  obtain ⟨i,j,h⟩ := h
  obtain ⟨k,l,g⟩ := g
  exact ⟨k+i,j+l,fun n => by
    rw [← Nat.add_assoc, h, show n+k+j = n+j+k by omega, g, Nat.add_assoc]⟩

/-- On the block starting at k², repeat the bit indexed by the first coordinate of k. -/
def stretch (a : Code) (n : ℕ) : Bool := a (Nat.unpair n.sqrt).1

theorem continuous_stretch : Continuous stretch :=
  continuous_pi fun _ => continuous_apply _

theorem recover {a b : Code} (h : Tail (stretch a) (stretch b)) : a = b := by
  obtain ⟨i,j,h⟩ := h
  funext t
  let k := Nat.pair t (i+j)
  have hk : i+j ≤ k := Nat.right_le_pair _ _
  specialize h (k*k)
  unfold stretch at h
  rw [Nat.sqrt_add_eq k (show i ≤ k+k by omega), Nat.sqrt_add_eq k (show j ≤ k+k by omega),
    show k.unpair = (t,i+j) from Nat.unpair_pair _ _] at h
  exact h

def tag (m : ℕ) (a : Code) (n : ℕ) : Bool :=
  if n % 2 = 0 then a (n / 2) else decide (n / 2 = m)

theorem continuous_tag (m : ℕ) : Continuous (tag m) := by
  apply continuous_pi
  intro n
  unfold tag
  split <;> first | exact continuous_const | exact continuous_apply _

theorem tag_eq {m n : ℕ} {a b : Code} (h : tag m a = tag n b) : m = n := by
  have e := congrFun h (2*m+1)
  simpa [tag, show (2*m+1) % 2 = 1 by omega, show (2*m+1) / 2 = m by omega] using e

def readBits (a : Code) (n : ℕ) : Bool := a (Nat.pair (2*n) 0 * Nat.pair (2*n) 0)

theorem read_tag (m : ℕ) (a : Code) : readBits (stretch (tag m a)) = a := by
  funext n
  simp [readBits, stretch, Nat.sqrt_eq, tag]

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Select the minimum of each compact fiber in a fixed real embedding. -/
theorem section_of_surj (q : Code → X) (hc : Continuous q) (hs : Surjective q) :
    ∃ s : X → Code, Measurable s ∧ ∀ x, q (s x) = x := by
  let e : Code → ℝ := fun a => (cantorSetHomeomorphNatToBool.symm a).val
  have he : Continuous e := continuous_subtypeVal.comp cantorSetHomeomorphNatToBool.symm.continuous
  have hi : Injective e := Subtype.val_injective.comp cantorSetHomeomorphNatToBool.symm.injective
  have hex (x : X) : ∃ a : Code, q a = x ∧ ∀ b, q b = x → e a ≤ e b := by
    obtain ⟨b,hb⟩ := hs x
    obtain ⟨a,ha,h⟩ := (isClosed_singleton.preimage hc : IsClosed (q ⁻¹' {x})).isCompact.exists_isMinOn
      ⟨b,hb⟩ he.continuousOn
    exact ⟨a,ha,isMinOn_iff.mp h⟩
  choose s hq hmin using hex
  refine ⟨s, (he.isClosedEmbedding hi |>.measurableEmbedding).measurable_comp_iff.mp (measurable_of_Iic ?_), hq⟩
  intro r
  have eq : (e ∘ s) ⁻¹' Iic r = q '' (e ⁻¹' Iic r) := by
    ext x
    constructor
    · intro hx
      exact ⟨s x,hx,hq x⟩
    · rintro ⟨b,hb,rfl⟩
      exact (hmin (q b) b rfl).trans hb
  rw [eq]
  exact ((isClosed_Iic.preimage he).isCompact.image hc).isClosed.measurableSet

end TwoContractingMaps
