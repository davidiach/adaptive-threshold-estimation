import ThresholdHC.Universal.FiniteDomain

/-! Sign checks for the integer budgets in [535, 791). -/
namespace ThresholdHC.Universal.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem b535 : Valid 535 551 := batch 535 16 (by decide +kernel)
private theorem b551 : Valid 551 567 := batch 551 16 (by decide +kernel)
private theorem b567 : Valid 567 583 := batch 567 16 (by decide +kernel)
private theorem b583 : Valid 583 599 := batch 583 16 (by decide +kernel)
private theorem b599 : Valid 599 615 := batch 599 16 (by decide +kernel)
private theorem b615 : Valid 615 631 := batch 615 16 (by decide +kernel)
private theorem b631 : Valid 631 647 := batch 631 16 (by decide +kernel)
private theorem b647 : Valid 647 663 := batch 647 16 (by decide +kernel)
private theorem b663 : Valid 663 679 := batch 663 16 (by decide +kernel)
private theorem b679 : Valid 679 695 := batch 679 16 (by decide +kernel)
private theorem b695 : Valid 695 711 := batch 695 16 (by decide +kernel)
private theorem b711 : Valid 711 727 := batch 711 16 (by decide +kernel)
private theorem b727 : Valid 727 743 := batch 727 16 (by decide +kernel)
private theorem b743 : Valid 743 759 := batch 743 16 (by decide +kernel)
private theorem b759 : Valid 759 775 := batch 759 16 (by decide +kernel)
private theorem b775 : Valid 775 791 := batch 775 16 (by decide +kernel)

theorem checked1 : Valid 535 791 :=
  (chain (chain (chain (chain b535
    b551)
    (chain b567
    b583))
    (chain (chain b599
    b615)
    (chain b631
    b647)))
    (chain (chain (chain b663
    b679)
    (chain b695
    b711))
    (chain (chain b727
    b743)
    (chain b759
    b775))))

end ThresholdHC.Universal.Finite
