import ThresholdHC.Universal.FiniteDomain

/-! Sign checks for the integer budgets in [791, 951). -/
namespace ThresholdHC.Universal.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem b791 : Valid 791 807 := batch 791 16 (by decide +kernel)
private theorem b807 : Valid 807 823 := batch 807 16 (by decide +kernel)
private theorem b823 : Valid 823 839 := batch 823 16 (by decide +kernel)
private theorem b839 : Valid 839 855 := batch 839 16 (by decide +kernel)
private theorem b855 : Valid 855 871 := batch 855 16 (by decide +kernel)
private theorem b871 : Valid 871 887 := batch 871 16 (by decide +kernel)
private theorem b887 : Valid 887 903 := batch 887 16 (by decide +kernel)
private theorem b903 : Valid 903 919 := batch 903 16 (by decide +kernel)
private theorem b919 : Valid 919 935 := batch 919 16 (by decide +kernel)
private theorem b935 : Valid 935 951 := batch 935 16 (by decide +kernel)

theorem checked2 : Valid 791 951 :=
  (chain (chain (chain b791
    b807)
    (chain b823
    (chain b839
    b855)))
    (chain (chain b871
    b887)
    (chain b903
    (chain b919
    b935))))

end ThresholdHC.Universal.Finite
