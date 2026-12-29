-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.AnalyticSupport.PaperLib.Analysis.ODE.AnalyticFlow
public import Periodic.ScalarAnalytic
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

theorem autonomous_tube : AutonomousTube := by
  intro U hU v hv T hT γ hc hm hd
  exact ODE.exists_analyticFlow_tube_of_trajectory_Icc hU hv hT hc hm hd

theorem analytic_ode : AnalyticODE := scalar_analytic autonomous_tube

end Periodic
