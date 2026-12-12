using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.Spikes;

internal sealed class MoralesCertificateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/Spikes/MoralesCertificate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive and negative endpoint masks determine balance of the signed products.",
        H("Sign profiles certify the chirotope relation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("full-chirotope-relation"),
                DeclarationHandle.Create(Module + ".full_chirotope"),
                H("The full signed chirotope relation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Each increasing five-element choice gives the signs obtained by appending an endpoint. Each "
                            + "increasing seven-element choice gives the signed cofactors obtained by deleting an endpoint. "
                            + "Positive and negative endpoint masks record these values.")),
                    Paragraph(Text("The explicit tables agree with the computed masks on all increasing choices. For every pair "
                            + "drawn from the two deduplicated tables, same-sign matches are absent exactly when opposite-sign "
                            + "matches are absent. The resulting balance extends to every ordered five-tuple and seven-tuple."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("chirotope-three-terms"),
                DeclarationHandle.Create(Module + ".three_term"),
                H("Three products at a common four-tuple"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Apply "),
                        Ref("D5/S3/Combinatorics/Matroids/Spikes/MoralesCertificate.full_chirotope"),
                        Text(" with the four common entries at the start of both tuples. Deleting one of the common entries "
                            + "produces a zero term because it repeats in one factor.")),
                    Paragraph(Text("For every ordered four-tuple and every a, b, c, d, write p(y,z) for the sign of the four-tuple "
                            + "followed by y, z. The terms p(a,b)p(c,d), −p(a,c)p(b,d), and p(a,d)p(b,c) are all zero or "
                            + "contain both signs."))),
                DescribeRole.Theorem))));
}
