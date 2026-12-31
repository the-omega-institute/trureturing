using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone;

internal sealed class InfiniteTreeTopologyRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeTopologyRefutation.";
    private static readonly LibraryNoteRef Conjecture =
        LibraryNoteRef.Create("D5/L/Convexity/hernandezcuenca2022hec");
    private static readonly LibraryNoteRef RayData =
        LibraryNoteRef.Create("D5/L/Convexity/he2024n6sac");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ray 207 has no forest realization and both tree conjectures fail at every party count from six onward.",
        H("Holographic extreme rays beyond finite trees"),
        Blocks(
            Paragraph(Text(
                "N counts physical parties. The purifier supplies one additional color. "
                + "Vertices of any one color may occur repeatedly. Capacities are nonnegative real numbers. "
                + "A tree topology may include zero edges, so acyclic positive support suffices.")),
            Describe.Lean(
                DescribeId.Create("infinite-tree-claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("Forest realizability of ray 207 or a surviving tree conjecture"),
                StatementSource.FromAuthor(ClaimFormula()),
                AssessedProvenance.FromRepo(Conjecture),
                Blocks(Paragraph(Text(
                    "The disjunction combines the open forest case with the two assertions of Section 6.2 "
                    + "at a single party count of at least six. C3 quantifies over every nowhere-zero "
                    + "holographic extreme ray. C4 requires equality of the real spans of two entropy cells. "
                    + "Each cell keeps the support and all minimizing sides for every coalition fixed."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("infinite-tree-result"), DeclarationHandle.Create(Prefix + "result"),
                H("Refutation for both parities and the second published ray"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(RayData),
                Blocks(Paragraph(Text(
                    "The published graph has twice the primitive coordinates of ray 207. "
                    + "Tight cut identities constrain canonical cut signatures. The coverage bounds "
                    + "would extend a simple path indefinitely in a finite forest. Doubling capacities "
                    + "transfers this contradiction to the primitive vector. "
                    + "For the family, start with ray 111 or its split E graph. Replacing a unique boundary "
                    + "vertex by a bulk vertex with three new leaves adds two parties. Coarsening recovers "
                    + "the old vector and tight subadditivity preserves extremality. Subtracting a small "
                    + "multiple of a weighting in the same cell shows that its span is a line. A tree "
                    + "with that span would yield a positive multiple of the forbidden vector."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hernandez-cuenca-hubeny-rota-2022-all-n-c3-c4-and-er207-refutation"),
                    ResolutionKind.Refuted))),
        []));

    private static Formula ClaimFormula()
    {
        Formula n = F.Id("N");
        Formula forest = Call("HasFiniteForestRealization", D(6), Seq(F.Id("Ray"), D(2, 0, 7), Dot, F.Id("primitive")));
        Formula conjectures = new Formula.Logic(Call("TreeTopologyConjecture", n),
            FormulaLogicOperator.Or, Call("TreeMinCutSubspaceConjecture", n));
        Formula bounds = new Formula.Relation(D(6), FormulaRelationOperator.LessThanOrEqual, n);
        Formula some = Bind(Exists, n, Seq(Mathbb, Grp(F.Id("N"))),
            new Formula.Logic(bounds, FormulaLogicOperator.And, Seq(Open, conjectures, Close)));
        Formula body = new Formula.Logic(forest, FormulaLogicOperator.Or, Seq(Open, some, Close));
        return Disp(new Formula.Logic(F.Id("claim"), FormulaLogicOperator.Iff, Seq(Open, body, Close)));
    }

    private static Formula Apply(Formula name, params Formula[] arguments) =>
        new Formula.Apply(name, [.. arguments]);

    private static Formula Call(string name, params Formula[] arguments) =>
        Apply(Seq(Operatorname, Grp(F.Id(name))), arguments);

    private static Formula Bind(Formula quantifier, Formula variable, Formula type, Formula body) =>
        Seq(quantifier, Sp, variable, Colon, Sp, type, Comma, Sp, body);
}
