using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class TowerDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, section \"Networks are sums of thin trees\": the tower", H("The paper, section \"Networks are sums of thin trees\": the tower"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/Tower.prop_tower"),
                H("prop_tower"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Paper: Proposition prop:tower.** \"There are G_n-sets X^(0) = G_n, …, X^(J) with equivariant projections that are b to one, such that (a) for every i the X_k, k ≠ i, generate a copy of U_h (in order), which acts freely; (b) c and X_i c always lie in different i-cosets, and π maps every i-coset bijectively onto one, exactly b of them onto each; (c) |X^(J)| ≤ const, and |G_n| has bounded quotients; (d) every element of G_n is a word of at most O(n+1)^7 letters X_k.\" An i-coset of stage j is an orbit of th i; VV are the chambers with coordinate 1, one in each coset (Paper.prop_tower_representatives), so their fibres count the cosets over a coset.")))))));
}
