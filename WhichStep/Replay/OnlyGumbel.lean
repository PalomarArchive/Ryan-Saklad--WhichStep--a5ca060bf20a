module

public import WhichStep.Replay.OnlyGumbelNearby
public import WhichStep.Replay.PairingOnLawsStatement

/-! # Matching Gumbel-max agreement on every pair of laws

Two exact samplers on an alphabet of at least three tokens share a source of noise. Suppose
they agree at least as often as Gumbel-max on every pair of laws. Then for each fixed law
the samplers agree almost surely. On every finite list of laws their responses have the
joint distribution of Gumbel-max (`onlyGumbel`). This follows from `onlyGumbelNearby`.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory

universe u

/-- **No sampler is better than Gumbel-max.** Two exact samplers on the same noise that agree, for
every two laws, at least as often as Gumbel-max does, are equal almost surely for each law and have
the joint law of Gumbel-max. -/
theorem onlyGumbel : OnlyGumbel.{u} := fun meas meas' cal cal' agree =>
  onlyGumbelNearby meas meas' cal cal' one_pos fun p q hp hq _ => agree p q hp hq

end WhichStep.Replay
