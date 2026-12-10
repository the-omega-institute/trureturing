using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HilbertOperators;

internal sealed class CriticalRecordComplementDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A transported complementary record with shrinking past component forces maximal earlier bulk compression unless the complement is zero.",
        H("Critical complementary record closure"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("critical-record-complement"),
                DeclarationHandle.Create("D5/S3/HilbertOperators/CriticalRecordComplement.critical_record_complement"),
                H("Transported compression criterion for a surjective terminal isometry"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a terminal isometry from a complete complex Hilbert space into the Hilbert sum of the bulk and record spaces. Each vector orthogonal to its range transports to a closed earlier complementary subspace, preserving its norm and replacing its record component by the past restriction of the original record. Assume these restrictions tend strongly to zero on fixed record vectors.")),
                    Paragraph(Text("At each earlier reading, q is the squared operator norm of the orthogonal projection into the earlier complement composed with the canonical bulk injection. This equals the norm of the corresponding positive bulk compression. Projection orthogonality and Cauchy-Schwarz bound the transported squared bulk norm by q times its total squared norm. The remaining squared record norm is exactly that of the restricted original record.")),
                    Paragraph(Text("Consequently q stays in the unit interval, and any nonzero terminal complementary vector forces q to tend to one. If q is bounded below one by a fixed positive margin at arbitrarily large sequence indices, the terminal isometry is surjective. Its adjoint applied to a terminal vector then provides a preimage. In general the squared norm of the projection onto its range complement is the original squared norm minus the squared norm of the adjoint image.")),
                    Paragraph(Text("The coupled standing radiation critical crossing in experiment #2624 supplies the exact strict backward transport and past-record restriction, and the energy estimates establishing vanishing bulk compression. The theorem formalizes the Hilbert-space inference from those analytic hypotheses."))),
                DescribeRole.Theorem)
        ), []));
}
