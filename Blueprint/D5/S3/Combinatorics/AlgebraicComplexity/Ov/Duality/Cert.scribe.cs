using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Ov.Duality;

internal sealed class CertDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Gauges as infima of weights", H("Gauges as infima of weights"),
        Blocks(
            Paragraph(Text("For an abstract commutative monoid with a covering relation: a function that is defined as the infimum of the weights of certificates is a gauge, if certificates can be multiplied and added along covers. Used for Theorem thm:duality (`Paper/Gauges.lean`) and Proposition prop:extend (`Paper/Extension.lean`).")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Ov/Duality/Cert.mul_mul"),
                H("mul_mul"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Covers can be multiplied.")))))));
}
