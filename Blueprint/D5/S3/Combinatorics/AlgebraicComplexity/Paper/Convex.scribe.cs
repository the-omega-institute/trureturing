using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class ConvexDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, section \"The main theorem\": sums with few terms and the price of a set", H("The paper, section \"The main theorem\": sums with few terms and the price of a set"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/Convex.prop_cube"),
                H("prop_cube"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Paper: Proposition prop:cube.** \"In the flat case let V ⊆ ℝᵏ be finite, P ⊆ V ∩ {±½e₁, …, ±½e_k} nonempty and ε > 0. There are a spectral point φ on V and c ≥ 0 with |c·d(x,y) − ‖x−y‖| < ε on V and c·g(P) ≤ √k + ε.\"")))))));
}
