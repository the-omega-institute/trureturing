using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Projective;

internal sealed class CentralProjectionWordsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Projective/CentralProjectionWords.";
    private static readonly LibraryNoteRef Primary =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/favacchio2026generalprojection");
    private static readonly LibraryNoteRef Coordinates =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/favacchiokettinger2026skewplanes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At any base of a finite configuration of pairwise skew complex even-dimensional planes, a finite central-projection group is cyclic.",
        H("Favacchio Conjecture 5.16"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("central-projection-incidence"),
                DeclarationHandle.Create(Prefix + "centralProjection_span_iff"),
                H("Incidence characterizes central projection"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Coordinates),
                Blocks(
                    Paragraph(DefinitionDsl.Text("Take three complex vector subspaces with the source and the target both complementary to the center. For nonzero representatives of points in the source and the target, the projectivized projection sends the source point to the target point exactly when the target representative belongs to the sum of the center with the line of the source representative."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("native-projection-group-cyclicity"),
                DeclarationHandle.Create(Prefix + "finite_projectionWordGroup_isCyclic"),
                H("Cyclicity of the finite central-projection group"),
                StatementSource.FromAuthor(Disp(CyclicityStatement())),
                AssessedProvenance.FromRepo(Primary, Coordinates),
                Blocks(
                    Paragraph(DefinitionDsl.Text("Let n be even and at least two. In complex projective dimension 2n+1 take a finite family of pairwise skew n-planes and choose any member as the base. Each edge projects a point from its source to its target with the third plane as center. The identity is the empty word, and word composition requires matching planes at consecutive endpoints. If the subgroup of permutations on the base given by all closed words is finite, it is cyclic.")),
                    Paragraph(DefinitionDsl.Text("In vector coordinates the ambient complex space has dimension 2n+2 and every subspace has dimension n+1. Skewness gives zero pairwise vector intersection. Together with the dimensions, this gives pairwise complementarity and defines the projections.")),
                    Paragraph(DefinitionDsl.Text("With fewer than three planes every closed word is the identity. Otherwise normalize three planes to the vertical plane and the graphs of zero and identity. Conjugation by the plane charts transports the words in both directions, carrying the chosen base to its coordinate base. The finite coordinate group is cyclic because n+1 is odd."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("favacchio-2026-conjecture-5-16"),
                    ResolutionKind.Proved)))));
    private static Formula CyclicityStatement()
    {
        var e = F.Id("E");
        var i = F.Id("J");
        var n = F.Id("n");
        var l = F.Id("L");
        var b = F.Id("b");
        var a = F.Id("a");
        var c = F.Id("c");
        var complex = Seq(Mathbb, Grp(F.Id("C")));
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var group = App("ProjectionWordGroup", l, b);
        var rankCondition = All(a, i, Equal(App("dim", App("L", a)), Seq(n, Sp, Plus, Sp, D(1))));
        var pairwiseDisjoint = All(a, i, All(c, i, Implies(
            Seq(a, Sp, Neq, Sp, c), App("Disjoint", App("L", a), App("L", c)))));
        var atEveryBase = All(b, i, Implies(App("Finite", group), App("IsCyclic", group)));
        var familyType = Seq(i, Sp, To, Sp, App("Submodule", complex, e));
        var forFamilies = All(l, familyType, Implies(Grouped(rankCondition), Implies(Grouped(pairwiseDisjoint), atEveryBase)));
        var ambientRank = Equal(App("dim", e), Seq(D(2), n, Sp, Plus, Sp, D(2)));
        var dimension = Implies(Seq(D(2), Sp, Leq, Sp, n),
            Implies(App("Even", n), Implies(ambientRank, forFamilies)));
        return All(e, Operator("FiniteDimensionalComplexVectorSpace"),
            All(i, Operator("FiniteType"), All(n, nat, dimension)));
    }

    private static Formula App(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Grouped(Formula body) => Seq(Open, body, Close);

    private static Formula Operator(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula All(Formula v, Formula type, Formula body) =>
        Seq(Forall, Sp, v, Colon, Sp, type, Comma, Sp, body);

    private static Formula Equal(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);

    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
