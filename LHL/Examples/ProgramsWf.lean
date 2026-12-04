-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at
--
--     http://www.apache.org/licenses/LICENSE-2.0
--
-- Unless required by applicable law or agreed to in writing, software
-- distributed under the License is distributed on an "AS IS" BASIS,
-- WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-- See the License for the specific language governing permissions and
-- limitations under the License.

/-
  Well-formedness of the example programs (`LHL/Examples/Programs.lean`),
  decided by the verified checker (`by decide` through `LHL.WfCheck`): the
  twelve programs are well-formed, the five `bad*` ones are not.
-/
import LHL.Examples.Programs
import LHL.WfCheck

namespace LHL.Examples

theorem arrayMax_wf : WfProgram arrayMax := by decide
theorem arrayMaxBuggy_wf : WfProgram arrayMaxBuggy := by decide
theorem svSafe_wf : WfProgram svSafe := by decide
theorem svBug_wf : WfProgram svBug := by decide
theorem factProg_wf : WfProgram factProg := by decide
theorem clampProg_wf : WfProgram clampProg := by decide
theorem bytesProg_wf : WfProgram bytesProg := by decide
theorem counterProg_wf : WfProgram counterProg := by decide
theorem searchProg_wf : WfProgram searchProg := by decide
theorem divProg_wf : WfProgram divProg := by decide
theorem noValProg_wf : WfProgram noValProg := by decide
theorem vacuousProg_wf : WfProgram vacuousProg := by decide

theorem badScope_not_wf : ¬ WfProgram badScope := by decide
theorem badArity_not_wf : ¬ WfProgram badArity := by decide
theorem badSize_not_wf : ¬ WfProgram badSize := by decide
theorem badDup_not_wf : ¬ WfProgram badDup := by decide
theorem badMain_not_wf : ¬ WfProgram badMain := by decide

end LHL.Examples
