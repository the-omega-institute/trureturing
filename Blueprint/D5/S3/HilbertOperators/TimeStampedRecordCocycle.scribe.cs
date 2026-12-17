using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HilbertOperators;

internal sealed class TimeStampedRecordCocycleDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact record balance and causal restart supply a continuous time-stamped isometric evolution on past-record subspaces.",
        H("Continuous time-stamped record cocycle"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("continuous-record-cocycle"),
                DeclarationHandle.Create("D5/S3/HilbertOperators/TimeStampedRecordCocycle.continuous_record_cocycle"),
                H("Norm-preserving record continuation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Two complex inner-product spaces carry the system and its records. The past projections are symmetric, nested and strongly continuous. The forward system cocycle is strongly continuous on ordered times. The linear record maps have interval support, exact squared norm balance and the causal restart identity.")),
                    Paragraph(Text("The extended step retains the past projection of the initial record and appends the new record. Its squared norm equals the initial system norm squared plus the squared norm of the initial past record. It maps into the final past subspace, has the past projection on the diagonal, and composes at all ordered times.")),
                    Paragraph(Text("Record continuity is a derived conclusion. Comparing two nearby intervals with their common larger interval bounds the record difference by the short-interval norm defect and the system-vector displacement, together with the norm defect at the other endpoint. The extended step is jointly strongly continuous on ordered times.")),
                    Paragraph(Text("The coupled marked radiation model supplies the record maps through its outgoing boundary traces weighted by the inverse square root of the outgoing speed. The analytic trace existence, support, restart and norm law enter as hypotheses."))),
                DescribeRole.Theorem)
        ), []));
}
