using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Ov.Duality;

internal sealed class AbstractDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Gauges on a commutative monoid with a covering relation", H("Gauges on a commutative monoid with a covering relation"),
        Blocks(
            Paragraph(Text("Let M be a commutative monoid (the tensors up to equivalence) with a relation \"t is covered by the finite family b\" (t is a sum of restrictions of the members of b). A gauge is a function p ≥ 0 on M with p(1) = 1, p(st) ≤ p(s)p(t), and p(t) ≤ ∑ p(b) whenever b covers t. This file has the definitions, infima of directed families of gauges (`isPre_iInf`, `keeps_iInf`), and the first facts on the numbers a with p(tⁿ) ≤ C·aⁿ (`IsPre.rad`). The proof of Proposition prop:gauge is in Paper/Gauges.lean.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Ov/Duality/Abstract.prod_bound"),
                H("prod_bound"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The bound for a product of powers, by the bounds for the powers.")))))));
}
