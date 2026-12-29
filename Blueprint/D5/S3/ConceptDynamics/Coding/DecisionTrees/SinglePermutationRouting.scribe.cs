using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Coding.DecisionTrees;

internal sealed class SinglePermutationRoutingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/Coding/DecisionTrees/SinglePermutationRouting.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A public demonstration color routes the target to one of two keys of a single unknown permutation. When both routes are feasible and their keys are distinct from each other and from the demonstration keys, fixed queries need three entries and adaptive queries need two.",
        H("Querying a single permutation with a demonstrated route"),
        Blocks(
            Paragraph(Text("The two public color maps have single-color fibers of size at most n − 5, and the union of any two fibers of the same map has size at most n − 2. Each pair of demonstration colors and each pair of target colors must differ. The public demonstration color selects one side, and the target is the color on that side at its target key. The public keys imply a nonempty carrier, and the fiber bounds imply at least six points.")),
            Describe.Lean(DescribeId.Create("routed-permutation-collisions"),
                DeclarationHandle.Create(Owner + "collisions"), H("Collisions after at most two fixed queries"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In the hard case both sides are feasible, and the distinct target keys lie outside the demonstration keys. A set of at most two fixed queries missing one target key admits two compatible permutations on that side with identical replies and different target colors. If both target keys were queried, a collision instead uses opposite sides.")),
                    Paragraph(Text("An unqueried key outside the four public keys lets a swap vary the missed target while preserving the replies and the demonstration. Three distinct colors remain after reserving the chosen demonstration entry, and two can be kept clear of the opposing target color. If no exterior key is available, exactly six points remain in the carrier and both color maps are injective. Swapping the two target entries preserves legality for a suitable pair. Across the two sides, one can fix common images at both target keys and complete the demonstrations separately."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("routed-permutation-fixed-budget"),
                DeclarationHandle.Create(Owner + "fixed_budget"), H("The fixed budget"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Three fixed queries always suffice by reading one demonstration key and both target keys. Two suffice exactly outside the hard case. A single feasible side needs only its target key, and a shared key can serve both target routes or serve a target and a demonstration. If no permutation is compatible, the recovery condition holds vacuously. In the hard case a fixed budget is feasible exactly when it is at least three."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("routed-permutation-adaptive-budget"),
                DeclarationHandle.Create(Owner + "adaptive_budget"), H("The adaptive budget"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Read one demonstration entry, then query the selected target key. This uses at most two queries on every compatible input. In the hard case a protocol with at most one query on each actual run has at most one common first key and cannot separate the corresponding collision. Thus its feasible budgets are exactly those of size at least two."))),
                DescribeRole.Theorem)),
        []));
}
