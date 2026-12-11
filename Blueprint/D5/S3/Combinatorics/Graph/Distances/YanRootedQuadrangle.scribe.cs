using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class YanRootedQuadrangleDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Distances/YanRootedQuadrangle";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/yanxiehuangxu2026median");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rooted quadrangles characterize rooted medians in isometrically labelled graphs and locate convex punctured cube faces.",
        H("Rooted quadrangles and punctured cube faces"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("toggle-coordinate"),
                DeclarationHandle.Create(Module + ".toggle"),
                H("Toggle a label coordinate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On finite subsets of a coordinate type with decidable equality, toggling one coordinate "
                    + "takes the symmetric difference of the subset with that coordinate's singleton."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("label-quadrangle"),
                DeclarationHandle.Create(Module + ".LabelQuadrangle"),
                H("The quadrangle condition in labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Fix a set of finite labels and a root label. For any label in the set, choose two distinct "
                    + "coordinates in which the label differs from the root. If each single toggle stays in "
                    + "the set, the double toggle must also stay in the set."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("rooted-quadrangle"),
                DeclarationHandle.Create(Module + ".RootedQuadrangle"),
                H("The quadrangle condition at a vertex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Fix a root of a simple graph. If a vertex has two distinct neighbors one step closer to "
                    + "the root, they must share a neighbor two steps closer to the root than the original vertex."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("rooted-quadrangle-iff-label-quadrangle"),
                DeclarationHandle.Create(Module + ".rootedQuadrangle_iff_labelQuadrangle"),
                H("Quadrangles in graph and label coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Let L be an injective labelling by finite sets of coordinates with decidable equality. "
                    + "Assume "), Math(F.In(IsometryEquation())), Text(
                    " for every pair of vertices, where Δ denotes symmetric difference. "
                    + "A descending edge changes a single coordinate toward the root label. "
                    + "The graph quadrangle condition at a root holds exactly when the label quadrangle "
                    + "condition holds in the image of L at that root's label."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rooted-quadrangle-of-medico"),
                DeclarationHandle.Create(Module + ".rootedQuadrangle_of_medico"),
                H("Medico roots satisfy the quadrangle condition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "At a medico root, the median of the root and two distinct lower neighbors completes "
                    + "their downward square."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("adjacent-roots-with-opposite-quadrangle-status"),
                DeclarationHandle.Create(Module + ".exists_adj_good_bad_of_connected"),
                H("An edge where the quadrangle condition changes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If a connected graph has a root satisfying the quadrangle condition and a root failing "
                    + "it, some adjacent pair has the same two properties. Take the first failing vertex "
                    + "on a walk from one root to the other."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exists-unique-median-of-rooted-quadrangle"),
                DeclarationHandle.Create(Module + ".existsUnique_median_of_rootedQuadrangle"),
                H("Unique medians at a quadrangle root"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "In a graph with the same injective, distance-preserving labels, a root "
                    + "satisfying the quadrangle condition has a unique median with every pair of vertices, "
                    + "including repetitions. The root supplies a vertex, and distinct labels give positive "
                    + "distance and hence reachability, so the graph is connected. Rank descent gives "
                    + "existence. After translating the root label "
                    + "to the empty set, the three median distance equalities force the median label to be "
                    + "the intersection of the translated labels of the pair."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exists-convex-punctured-cube-face"),
                DeclarationHandle.Create(Module + ".exists_convex_punctured_cube_face"),
                H("A convex cube face with one missing vertex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Suppose two adjacent roots have opposite quadrangle status in a graph with the same "
                    + "isometric labels. There are a base label, a set of three varying coordinates, and a "
                    + "missing subset of them. A subset of those coordinates occurs as an offset from the base "
                    + "exactly when it differs from the missing subset. The seven remaining offsets give "
                    + "a vertex injection that preserves symmetric-difference distance and whose induced "
                    + "image contains every ambient shortest walk between its vertices. A coordinate on "
                    + "which the endpoints agree cannot change along such a walk."))),
                DescribeRole.Theorem)),
        []));

    private static Formula IsometryEquation()
    {
        var x = F.Id("x");
        var y = F.Id("y");
        var difference = F.Seq(Call("L", x), F.Sp, F.Delta, F.Sp, Call("L", y));
        return Equal(Call("d", x, y), F.Seq(F.Lvert, F.Sp, difference, F.Sp, F.Rvert));
    }
}
