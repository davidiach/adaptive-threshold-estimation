import ThresholdHC.Universal.FiniteDomain

/-! Sign checks for the integer budgets in [51, 535). -/
namespace ThresholdHC.Universal.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem b51 : Valid 51 67 := batch 51 16 (by decide +kernel)
private theorem b67 : Valid 67 83 := batch 67 16 (by decide +kernel)
private theorem b83 : Valid 83 99 := batch 83 16 (by decide +kernel)
private theorem b99 : Valid 99 115 := batch 99 16 (by decide +kernel)
private theorem b115 : Valid 115 131 := batch 115 16 (by decide +kernel)
private theorem b131 : Valid 131 147 := batch 131 16 (by decide +kernel)
private theorem b147 : Valid 147 163 := batch 147 16 (by decide +kernel)
private theorem b163 : Valid 163 179 := batch 163 16 (by decide +kernel)
private theorem b179 : Valid 179 195 := batch 179 16 (by decide +kernel)
private theorem b195 : Valid 195 211 := batch 195 16 (by decide +kernel)
private theorem b211 : Valid 211 227 := batch 211 16 (by decide +kernel)
private theorem b227 : Valid 227 243 := batch 227 16 (by decide +kernel)
private theorem b243 : Valid 243 259 := batch 243 16 (by decide +kernel)
private theorem b259 : Valid 259 275 := batch 259 16 (by decide +kernel)
private theorem b275 : Valid 275 291 := batch 275 16 (by decide +kernel)
private theorem b291 : Valid 291 307 := batch 291 16 (by decide +kernel)
private theorem b307 : Valid 307 323 := batch 307 16 (by decide +kernel)
private theorem b323 : Valid 323 339 := batch 323 16 (by decide +kernel)
private theorem b339 : Valid 339 355 := batch 339 16 (by decide +kernel)
private theorem b355 : Valid 355 371 := batch 355 16 (by decide +kernel)
private theorem b371 : Valid 371 387 := batch 371 16 (by decide +kernel)
private theorem b387 : Valid 387 403 := batch 387 16 (by decide +kernel)
private theorem b403 : Valid 403 419 := batch 403 16 (by decide +kernel)
private theorem b419 : Valid 419 435 := batch 419 16 (by decide +kernel)
private theorem b435 : Valid 435 451 := batch 435 16 (by decide +kernel)
private theorem b451 : Valid 451 467 := batch 451 16 (by decide +kernel)
private theorem b467 : Valid 467 483 := batch 467 16 (by decide +kernel)
private theorem b483 : Valid 483 499 := batch 483 16 (by decide +kernel)
private theorem b499 : Valid 499 515 := batch 499 16 (by decide +kernel)
private theorem b515 : Valid 515 531 := batch 515 16 (by decide +kernel)
private theorem b531 : Valid 531 535 := batch 531 4 (by decide +kernel)

theorem checked0 : Valid 51 535 :=
  (chain (chain (chain (chain b51
    (chain b67
    b83))
    (chain (chain b99
    b115)
    (chain b131
    b147)))
    (chain (chain (chain b163
    b179)
    (chain b195
    b211))
    (chain (chain b227
    b243)
    (chain b259
    b275))))
    (chain (chain (chain (chain b291
    b307)
    (chain b323
    b339))
    (chain (chain b355
    b371)
    (chain b387
    b403)))
    (chain (chain (chain b419
    b435)
    (chain b451
    b467))
    (chain (chain b483
    b499)
    (chain b515
    b531)))))

end ThresholdHC.Universal.Finite
