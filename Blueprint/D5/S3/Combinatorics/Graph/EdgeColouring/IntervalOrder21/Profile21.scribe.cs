using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder21;

internal sealed class Profile21Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/EdgeLabeling/lin2026takagi");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every order-21 span-35 coloring gives a normalized integer profile.",
        H("Normalized potential inequalities at order 21"),
        Blocks(
            Describe.Lean(DescribeId.Create("intervalorder21-profile21-idx"),
                DeclarationHandle.Create(Prefix + "Idx"), H("Index type"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("Index type for the normalized potential."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalorder21-profile21-atindex"),
                DeclarationHandle.Create(Prefix + "atIndex"), H("Cut index"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("Cut index for the normalized potential."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalorder21-profile21-interior"),
                DeclarationHandle.Create(Prefix + "interior"), H("Interior cuts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("Interior cuts for the normalized potential."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalorder21-profile21-left"),
                DeclarationHandle.Create(Prefix + "left"), H("Left index"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("Left index for the normalized potential."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalorder21-profile21-right"),
                DeclarationHandle.Create(Prefix + "right"), H("Right index"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("Right index for the normalized potential."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalorder21-profile21-step"),
                DeclarationHandle.Create(Prefix + "step"), H("Positive comparison step"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("Positive comparison step for the normalized potential."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalorder21-profile21-demand"),
                DeclarationHandle.Create(Prefix + "demand"), H("Required second difference"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("Required second difference for the normalized potential."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalorder21-profile21-profile"),
                DeclarationHandle.Create(Prefix + "Profile"), H("Potential and width inequalities"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The constraints apply at every interior cut. A zero width imposes the step-one second difference 2, and a positive width imposes a second difference of at least that width. Adjacent widths differ by at most one. " +
                    "For 1 ≤ x ≤ y < 21 with y−x < b(x)+b(y), the order-only consequence of Lin’s Theorem 11.1 bounds the number of colors in [x,y] by min(20, y−x+b(x)+b(y)−1), since the maximum degree is at most 20. " +
                    "In potential coordinates this gives Z(x)−Z(x−1)+Z(y)−Z(y+1) ≥ 2(y−x+1)−min(20, y−x+b(x)+b(y)−1)."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalorder21-profile21-comparison"),
                DeclarationHandle.Create(Prefix + "comparison"), H("The integral comparison table"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The comparison values have denominator 63 before scaling."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalorder21-profile21-initialbounds"),
                DeclarationHandle.Create(Prefix + "InitialBounds"), H("Normalized scalar bounds"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Z is integer valued with endpoints Z(0)=0, Z(1)=2, Z(20)=45−H and Z(21)=42−H. The interior lower bounds come from the scaled comparison and the upper bounds from the total color multiplicity 35. Every width lies between zero and min(x,21−x)."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalorder21-profile21-normalized"),
                DeclarationHandle.Create(Prefix + "normalized_profile"), H("Extraction from a coloring"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The comparison inequalities at both endpoints force H between 50 and 55. The potential Z=2x−C(x) is integral. The triangular identity, adjacent-width estimate and exact window multiplicity give all profile inequalities."))), DescribeRole.Theorem))));
}
