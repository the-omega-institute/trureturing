using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.Tricyclic;

internal sealed class TricyclicExtremalDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The directed-edge nonbacktracking Kemeny constant has a unique maximizing simple graph up to isomorphism at each tricyclic order.",
        H("Tricyclic maximizers of the edge-space Kemeny constant"),
        Blocks(
            Paragraph(Text("The graph is finite, connected and simple with minimum degree at least two and m = n + 2 edges. The walk chooses uniformly among nonreversing successor darts. The Kemeny constant uses the uniform average of mean first-hitting times with zero self-hitting time, as in equations (2.3)–(2.4) of Wei Li, Wensheng Sun and Yujun Yang, *Extremal problems for nonbacktracking Kemeny's constant*. The question in §6 for fixed cyclomatic numbers greater than three remains open here. https://arxiv.org/pdf/2612.12817v1#page=22")),
            Describe.Lean(DescribeId.Create("tricyclic-extremal"),
                DeclarationHandle.Create(Prefix + "tricyclic_extremal"),
                H("Sharp bound and all equality graphs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The class is empty for n < 4. At every admissible order a graph attains the bound exactly when it is isomorphic to the indicated realization."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("large-extremal"),
                DeclarationHandle.Create(Prefix + "large_extremal"),
                H("Three balanced cycles attached to a common hub"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For n ≥ 10 the maximizing graph consists of three disjoint cycles and one extra hub. A single bridge joins the hub to one vertex of each cycle. The cycle lengths sum to n − 1, are at least three and differ by at most one. Permuting the lengths among the arms does not change the isomorphism class."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("large-kemeny-maximum-formula"),
                DeclarationHandle.Create(Prefix + "largeKemenyMaximum_formula"),
                H("Exact value for n at least ten"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The bound is (55m² − 99m − 27 − 10ε)/(18m), where m = n + 2 and ε is zero when 3 divides m − 3 and one otherwise."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("small-extremal"),
                DeclarationHandle.Create(Prefix + "small_extremal"),
                H("Exact small-order maximizing graphs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("At orders 4, 5, 6, 7, 8 and 9 the maxima are respectively 133/12, 2741/210, 769/48, 302/15, 1151/50 and 611/22. Each value is attained by exactly one isomorphism class.")),
                    Paragraph(Text("The six graphs in order are K₄. Two triangles with one shared vertex and one edge between their nonshared vertices. Two disjoint triangles with two edges from one vertex of the first to two vertices of the second. A triangle joined by a bridge to a degree-three vertex of a diamond. A four-cycle joined in the same way to a diamond. Three disjoint triangles with two bridges from the same vertex of one triangle to one vertex of each other triangle."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tricyclic-attainment"),
                DeclarationHandle.Create(Prefix + "tricyclic_attainment"),
                H("The bound is attained at each admissible order"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The listed subdivisions are connected simple graphs with the required vertex count, edge count and minimum degree. Their directed-edge first-hitting constants equal the sharp bounds."))), DescribeRole.Theorem))));
}
