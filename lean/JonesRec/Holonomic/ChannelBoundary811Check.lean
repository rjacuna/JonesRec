import JonesRec.Holonomic.ChannelBoundary811

/-! The actual top state can be nonzero one layer beyond the readout support.
This regression excludes using the readout's bound for every flux coordinate. -/
namespace JonesRec.Holonomic.ChannelBoundary811Check

theorem top_layer :
    WeightedChannelState811.state (2 : ℚ) 0 1 0 0 ![1,1,0,0] = 2205/8 ∧
    WeightedChannelState811.state (2 : ℚ) 0 1 0 0 (fun _ => 0) = 0 := by
  norm_num [WeightedChannelState811.state,WeightedChannelState811.scalar,
    ChannelState811.tensor,ChannelTensorState.tensorState,ChannelState811.vertices,
    ChannelState811.vec,QSeries.TwistedChannel.state,QSeries.TwoIndexChannel.state,
    QSeries.TwistedChannel.source,QSeries.TwoIndexChannel.source,
    QSeries.TwistedChannel.term,QSeries.TwoIndexChannel.term,
    QSeries.TwistedChannel.weight,QSeries.TwoIndexChannel.weight,
    TwistedSource811.scale,NewtonSource811.edgeWeight,QSeries.rf,QSeries.qfac,
    QSeries.qn,Fin.prod_univ_succ]

#print axioms top_layer
end JonesRec.Holonomic.ChannelBoundary811Check
