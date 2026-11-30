using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.CaseI;

internal sealed class FklDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The polynomials of complete networks", H("The polynomials of complete networks"),
        Blocks(
            Paragraph(Text("f_{k,ℓ} = Σ_σ ∏_a x_{a, σ|a}, the sum over all σ that give a string of ℓ bits to every pair of [k]. A table a has variables x_{a,t}, t : [k] → strings (with t a = 0 for the variables that occur).")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/CaseI/Fkl.cf_fkl"),
                H("cf_fkl"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The coefficients.")))))));
}
