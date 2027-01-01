import Intersective.BourgainRaw
import Intersective.BourgainScale
import Intersective.VMVT
import Intersective.QuasiClassical

/-! # The Weyl inequality of Appendix A

Degree two uses the classical Weyl bound. In degree k ≥ 3 the
Vinogradov shift argument applies the critical mean-value theorem in
degree k−1. Taking the k(k−1)-th root gives Bourgain's exponent.
-/

noncomputable section

namespace Intersective

theorem bourgainWeyl_of_critical {d : ℕ} (hd : 1 ≤ d) (hvmvt : CriticalVMVT d) :
    BourgainWeyl (d+1) :=
  bourgain_of_raw hd (Bourgain.raw_of_vmvt hd hvmvt)

/-- The polynomial estimate used on the minor arcs, for every degree k ≥ 2. -/
theorem bourgainWeyl {k : ℕ} (hk : 2 ≤ k) : BourgainWeyl k := by
  rcases eq_or_lt_of_le hk with rfl | hk'
  · exact bourgainWeyl_two
  · have hd : 1 ≤ k-1 := by omega
    exact (Nat.sub_add_cancel (show 1 ≤ k by omega)) ▸
      bourgainWeyl_of_critical hd (critical_vmvt hd)

end Intersective
