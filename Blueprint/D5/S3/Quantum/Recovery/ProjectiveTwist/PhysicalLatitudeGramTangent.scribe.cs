using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;
internal sealed class PhysicalLatitudeGramTangentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Canonical Gram tangency in the original four-source latitude",
        H("Canonical Gram tangency in the original four-source latitude"), Blocks(
            Describe.Lean(DescribeId.Create("rt-latitude-canonical-physical-comp"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeGramTangent.canonical_physical_comp"),
                H("A canonical pivot representation preserves the actual calibrated Gram"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The phase-normalized second spinor is reconstructed from actual Gram entries around a nonparallel pivot. This changes the factor gauge but preserves the original calibrated positivity predicate exactly."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-latitude-orthogonal-pivot-lipschitz"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeGramTangent.orthogonal_pivot_lipschitz"),
                H("An orthogonal baseline pivot bounds the canonical second coordinate"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With entrywise Gram error at most one half, the pivot adapter proves a uniform factor-five norm bound. The original exact-half witness has an orthogonal first pair in its literal written construction."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-latitude-corrected-gram-tangent"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeGramTangent.corrected_gram_linear_zero_diag"),
                H("The exact spinor correction makes the first variation unit-diagonal tangent"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The correction removes the quadratic diagonal displacement algebraically for two normalized endpoints instead of assuming a smooth chart."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-latitude-corrected-quadratic-remainder"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeGramTangent.corrected_remainder_bound"),
                H("The corrected, normalized Gram linearization has a uniform quadratic remainder"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A max-entry bound on the factor increment gives the quadratic Gram error. The physical specialization is an input to the strict-basin argument; it is not the original chart localization theorem or a general RT result."))), DescribeRole.Theorem))));
}
