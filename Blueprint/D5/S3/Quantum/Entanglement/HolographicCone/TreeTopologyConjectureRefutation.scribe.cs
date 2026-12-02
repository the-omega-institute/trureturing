using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone;

internal sealed class TreeTopologyConjectureRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/HolographicCone/TreeTopologyConjectureRefutation.";
    private static readonly LibraryNoteRef Conjecture =
        LibraryNoteRef.Create("D5/L/HolographicCone/hernandezcuenca2022hec");
    private static readonly LibraryNoteRef RayData =
        LibraryNoteRef.Create("D5/L/HolographicCone/he2024n6sac");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Six-party holographic extreme ray #111 admits no finite tree realization, refuting Conjecture (C3).",
        H("A counterexample to the tree topology conjecture"),
        Blocks(
            Paragraph(Text(
                "A model has finitely many vertices, symmetric nonnegative real capacities and no self-edges. "
                + "A partial labeling assigns boundary colors to vertices and covers every color, including the purifier. "
                + "The entropy of a coalition is the least capacity of a cut containing precisely the boundary vertices "
                + "whose colors occur in that coalition. Purity identifies complementary coalitions.")),
            Paragraph(Text(
                "A tree model has a connected acyclic topology on its full vertex set containing every positive-capacity edge. "
                + "Edges of the topology may have zero capacity.")),
            new DocumentBlock.DisplayFormula(TreeModelFormula()),
            Paragraph(Text(
                "Nowhere-zero means strict positivity on each nonempty proper coalition. "
                + "Extremality means that the vector is holographic and that in every decomposition "
                + "into two holographic vectors, both summands are nonnegative scalar multiples of the original vector.")),
            Describe.Lean(
                DescribeId.Create("tree-topology-claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("Conjecture (C3) of Hernández-Cuenca, Hubeny and Rota"),
                StatementSource.FromAuthor(ClaimFormula()),
                AssessedProvenance.FromLiterature(Conjecture),
                Blocks(Paragraph(Text(
                    "Section 6.2 asks whether every nowhere-zero extreme ray of the holographic entropy cone "
                    + "admits a graph model with tree topology. The claim ranges over every positive number of "
                    + "parties and imposes the entropy equality for every coalition, including the purifier."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("tree-topology-result"), DeclarationHandle.Create(Prefix + "result"),
                H("Six-party ray #111 refutes Conjecture (C3)"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(RayData),
                Blocks(Paragraph(Text(
                    "The published four-cycle graph realizes ray #111. Tight subadditivity equations determine "
                    + "the ray up to a scalar, which proves extremality in the subadditivity cone and hence in "
                    + "the holographic entropy cone. In a putative tree realization, the smallest minimum cut "
                    + "for each coalition gives each vertex a Boolean signature. The full-coalition cut has zero "
                    + "capacity, so the proof can work inside its side. Tight cut inequalities constrain the "
                    + "signatures and their contacts with singleton sides. A finite certificate bounds the color sets reachable "
                    + "through coalition components and excludes every signature at the root of a finite bulk tree. "
                    + "The obstruction applies at arbitrary vertex count and arbitrary nonnegative real capacities."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hernandez-cuenca-hubeny-rota-2022-c3-tree-topology-refutation"),
                    ResolutionKind.Refuted))),
        []));

    private static Formula TreeModelFormula()
    {
        Formula n = F.Id("N"), g = F.Id("G"), t = F.Id("T");
        Formula vertices = Call("Fin", Call("numVerts", g));
        Formula containsSupport = new Formula.Relation(Call("support", g), FormulaRelationOperator.LessThanOrEqual, t);
        Formula topology = Bind(Exists, t, Call("SimpleGraph", vertices),
            new Formula.Logic(Call("IsTree", t), FormulaLogicOperator.And, containsSupport));
        Formula body = new Formula.Logic(Call("IsTreeModel", g), FormulaLogicOperator.Iff, Seq(Open, topology, Close));
        return Disp(Bind(Forall, n, Seq(Mathbb, Grp(F.Id("N"))),
            Bind(Forall, g, Call("GraphModel", n), body)));
    }

    private static Formula ClaimFormula()
    {
        Formula n = F.Id("N"), s = F.Id("S"), t = F.Id("T"), x = F.Id("X");
        Formula coalitions = Call("Finset", Call("Fin", Seq(n, Plus, D(1))));
        Formula entropyMatches = Bind(Forall, x, coalitions,
            new Formula.Relation(Call("entropy", t, x), FormulaRelationOperator.Equal, Apply(s, x)));
        Formula realization = Bind(Exists, t, Call("GraphModel", n),
            new Formula.Logic(Call("IsTreeModel", t), FormulaLogicOperator.And, Seq(Open, entropyMatches, Close)));
        Formula hypotheses = Seq(D(1), Sp, Leq, Sp, n, Sp, To, Sp, Call("IsNowhereZero", n, s), Sp, To, Sp,
            Call("IsExtremeRayHEC", n, s), Sp, To, Sp, realization);
        Formula quantifiers = Bind(Forall, n, Seq(Mathbb, Grp(F.Id("N"))),
            Bind(Forall, s, Seq(coalitions, To, Seq(Mathbb, Grp(F.Id("R")))), hypotheses));
        return Disp(new Formula.Logic(F.Id("claim"), FormulaLogicOperator.Iff, Seq(Open, quantifiers, Close)));
    }

    private static Formula Apply(Formula name, params Formula[] arguments) =>
        new Formula.Apply(name, [.. arguments]);

    private static Formula Call(string name, params Formula[] arguments) =>
        Apply(Seq(Operatorname, Grp(F.Id(name))), arguments);

    private static Formula Bind(Formula quantifier, Formula variable, Formula type, Formula body) =>
        Seq(quantifier, Sp, variable, Colon, Sp, type, Comma, Sp, body);
}
