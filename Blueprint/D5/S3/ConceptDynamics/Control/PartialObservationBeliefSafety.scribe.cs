using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Control;

internal sealed class PartialObservationBeliefSafetyDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/ConceptDynamics/Control/PartialObservationBeliefSafety.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Partial-observation belief safety is hereditary and finite safe states bound the stabilization horizon.",
        H("Partial Observation Belief Safety"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("greatest-downward-closed"),
                DeclarationHandle.Create(Prefix + "greatest_downward_closed"),
                H("Indefinite viability is hereditary"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For any types of states, actions and observations, deterministic step map and observation function, and safe predicate K: if B is included in C and C belongs to the greatest viable family, then B does too. A belief is a predicate on states. An available action must send its whole image into the safe predicate and preserve viability along every nonempty observation fiber. A smaller belief uses the same action; its image and every fiber are included in the larger corresponding sets. The downward closure of any postfixed family is therefore postfixed."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("greatest-empty-iff-nonempty-action"),
                DeclarationHandle.Create(Prefix + "greatest_empty_iff_nonempty_action"),
                H("The empty belief is viable exactly when an action exists"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For the empty belief all safety and observation obligations are vacuous, but the existential action requirement is not. Accordingly an empty action type makes even the empty belief nonviable. This handles the degenerate fiber explicitly."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("horizon-downward-closed"),
                DeclarationHandle.Create(Prefix + "horizon_downward_closed"),
                H("Every finite horizon is hereditary"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every natural horizon n, if B is included in C and C survives n steps, then B survives n steps. At horizon zero the only condition is inclusion in the safe predicate. The successor horizon inherits the action and applies the induction hypothesis to each nonempty smaller observation fiber, which is included in the larger fiber."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-safe-state-horizon-bound"),
                DeclarationHandle.Create(Prefix + "finite_safe_state_horizon_bound"),
                H("A finite list of safe states bounds stabilization by its powerset size"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For any finite list of length m that contains every safe state, there exists a natural n no greater than 2^m such that, for every belief B, membership in the greatest viable family is equivalent to n-step safety. The formal bound uses the recursive budget of the covering list: the empty list has budget one, and adding a state doubles the budget. The proof identifies it with two to the power of the list length. A list covering the safe states enumerates all safe beliefs, with repetitions allowed, by taking each state either present or absent. The enumeration has length two to the power of the list length. Every successor horizon is included in its predecessor.")),
                    Paragraph(Text(
                        "Until stabilization, a surviving safe belief has been lost at each step, so the count of surviving entries in the enumeration decreases strictly. A decreasing natural count cannot drop more often than its initial bound. At stabilization the horizon is postfixed and equals the semantic greatest viable family.")),
                    Paragraph(Text(
                        "The claim is an exact existence bound for the predicate-level model. It does not assert a runnable policy, a bound on its computational complexity, or a result for belief-dependent available actions."))),
                DescribeRole.Theorem))));
}
