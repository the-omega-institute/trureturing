using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class YanResolutionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Distances/YanResolution";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/yanxiehuangxu2026median");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite connected induced K₂,₄-free graphs with a medico vertex and a non-medico vertex contain a convex induced obstruction.",
        H("The convex obstruction in Yan, Xie, Huang and Xu’s Problem 5.2"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("exists-finset-labelling-of-medico"),
                DeclarationHandle.Create(Module + ".exists_finset_labelling_of_medico"),
                H("Finite-set labels from a Boolean cube embedding"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "In a finite connected simple graph with a medico vertex and no induced K₂,₃, each "
                    + "vertex can be labelled injectively by a subset of a common finite coordinate set. "
                    + "Take the true coordinates of its Boolean cube image. The distance between two "
                    + "vertices is the cardinality of the symmetric difference of their labels."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("punctured-cube-three"),
                DeclarationHandle.Create(Module + ".puncturedCube3"),
                H("The punctured Boolean 3-cube"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take the induced subgraph on all nonzero Boolean words of length three. The paper's "
                    + "illustration deletes the all-one word. Complementing all three bits identifies "
                    + "the two induced graphs."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("exists-convex-punctured-cube"),
                DeclarationHandle.Create(Module + ".exists_convex_punctured_cube"),
                H("A convex induced punctured cube across a change of root"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Suppose an injective labelling by finite sets in a coordinate type with decidable equality "
                    + "identifies graph distances with symmetric-difference cardinalities. If two adjacent roots "
                    + "have opposite quadrangle status, their punctured face yields an induced graph embedding "
                    + "of the punctured Boolean 3-cube. Enumerate the three varying coordinates and translate "
                    + "the offsets by symmetric difference with the missing offset. This sends the zero word "
                    + "to the missing offset and preserves all Hamming distances. The resulting image contains "
                    + "every ambient shortest walk between its vertices."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exists-convex-punctured-cube-or-k23"),
                DeclarationHandle.Create(Module + ".exists_convex_punctured_cube_or_k23"),
                H("A convex induced punctured cube or K₂,₃"),
                StatementSource.FromAuthor(F.Disp(ObstructionStatement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Here Induced(G,H) means that H admits an induced embedding into G. "
                        + "ConvexInduced(G,H) additionally requires the image of that embedding to contain "
                        + "every ambient shortest walk between its vertices. By the paper's definitions, a "
                        + "medico vertex implies connectedness. In a connected graph the repeated vertex "
                        + "is the unique median whenever a triple has a repetition, so the two medico "
                        + "definitions coincide.")),
                    Paragraph(Text(
                        "If there is an induced K₂,₃, its image is closed under ambient shortest-path intervals. "
                        + "In the other case, the medico root and K₂,₃ exclusion give an isometric Boolean "
                        + "cube labelling. The medico root satisfies the rooted quadrangle condition. A "
                        + "non-medico root fails that condition because quadrangles in the isometric labels "
                        + "give unique rooted medians. A connecting walk supplies an edge across the two root "
                        + "classes. The failed quadrangle at one root and square completions at the other "
                        + "locate a three-coordinate face with exactly one missing offset. Translating the "
                        + "offsets identifies the other seven vertices with the punctured Boolean 3-cube "
                        + "and preserves the ambient convex image."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("yan-xie-huang-xu-2026-problem-5-2"),
                    ResolutionKind.Proved))),
        []));

    private static Formula ObstructionStatement()
    {
        var vertices = F.Id("V");
        var graph = F.Id("G");
        var root = F.Id("r");
        var k23 = new Formula.Subscript(F.Id("K"), F.Grp(F.D(2), F.Comma, F.D(3)));
        var k24 = new Formula.Subscript(F.Id("K"), F.Grp(F.D(2), F.Comma, F.D(4)));
        var punctured = new Formula.Power(new Formula.Subscript(F.Id("Q"), F.D(3)), F.Minus);
        return F.Seq(
            F.Forall, F.Sp, F.Open, vertices, F.Sp, F.Colon, F.Sp, F.Id("Type"), F.Close, F.Sp,
            F.OpenBracket, Call("Finite", vertices), F.CloseBracket, F.Sp,
            F.Open, graph, F.Sp, F.Colon, F.Sp, Call("SimpleGraph", vertices), F.Close, F.Comma, F.Sp,
            Call("Connected", graph), F.Sp, F.Land, F.Sp,
            F.Open, F.Exists, F.Sp, F.Mu, F.Sp, F.InMacro, F.Sp, vertices, F.Comma, F.Sp,
            Call("Medico", graph, F.Mu), F.Close, F.Sp, F.Land, F.Sp,
            F.Open, F.Exists, F.Sp, root, F.Sp, F.InMacro, F.Sp, vertices, F.Comma, F.Sp,
            F.Neg, F.Sp, Call("Medico", graph, root), F.Close, F.Sp, F.Land, F.Sp,
            F.Neg, F.Sp, Call("Induced", graph, k24), F.Sp, F.Implies, F.Sp,
            F.Open, Call("ConvexInduced", graph, punctured), F.Sp, F.Lor, F.Sp,
            Call("ConvexInduced", graph, k23), F.Close);
    }
}
