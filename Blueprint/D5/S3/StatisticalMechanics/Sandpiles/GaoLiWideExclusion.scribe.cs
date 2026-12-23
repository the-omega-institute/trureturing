using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.Sandpiles;

internal sealed class GaoLiWideExclusionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/StatisticalMechanics/Sandpiles/GaoLiWideExclusion";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/FiniteGroups/gaoli2020sandpileidentity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "All ordered strong path grids satisfy the complete maximal identity classification.", H("Gao–Li Conjecture 6.2"),
        Blocks(
            Describe.Lean(DescribeId.Create("gaoliwideexclusion-singular-column-weight-dvd-mass"),
                DeclarationHandle.Create(Module + ".singular_column_weight_dvd_mass"),
                H("singular column weight dvd mass"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("All ordered strong path grids satisfy the complete maximal identity classification."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaoliwideexclusion-singular-six-dvd-mass"),
                DeclarationHandle.Create(Module + ".singular_six_dvd_mass"),
                H("singular six dvd mass"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("All ordered strong path grids satisfy the complete maximal identity classification."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaoliwideexclusion-not-cmip-width-at-least-three"),
                DeclarationHandle.Create(Module + ".not_cmip_width_at_least_three"),
                H("not cmip width at least three"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("All ordered strong path grids satisfy the complete maximal identity classification."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaoliwideexclusion-gao-li-conjecture62"),
                DeclarationHandle.Create(Module + ".gao_li_conjecture62"),
                H("Gao–Li Conjecture 6.2"), StatementSource.FromAuthor(Disp(ClaimProposition())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every natural i and j with 2 ≤ i ≤ j, complete maximal identity holds exactly when i = 2 and either j = 2 or j is congruent to 1 modulo 3. The width-two equivalence and the exclusion of all wider ordered grids give the two directions."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("gao-li-2020-conjecture-6-2"),
                    ResolutionKind.Proved)))));
    private static Formula ClaimProposition()
    {
        Formula i = X("i"), j = X("j"), s = X("s");
        Formula length = new Formula.Logic(Equal(j, D(2)), FormulaLogicOperator.Or,
            Equal(At(Qualified("Nat", "mod"), j, D(3)), D(1)));
        return All("i", Naturals(), All("j", Naturals(),
            Implication(LE(D(2), i), Implication(LE(i, j),
                Equivalence(All("s", VertexType(i, j), LocalCall("maximalIdentityAt", i, j, s)),
                    Conjunction(Equal(i, D(2)), length))))));
    }

    private static Formula X(string name) => F.Id(name);
    private static Formula Naturals() => Seq(Mathbb, Grp(X("N")));
    private static Formula Named(string name) => Seq(Operatorname, Grp(X(name)));
    private static Formula Qualified(params string[] names) =>
        names.Select(Named).Aggregate((left, right) => Seq(left, Dot, right));
    private static Formula Local(string name) => Named(name);
    private static Formula LocalCall(string name, params Formula[] arguments) => At(Local(name), arguments);
    private static Formula At(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Typed(Formula value, Formula type) => Parenthesized(Seq(value, Colon, Sp, type));
    private static Formula FinOf(Formula size) => At(Qualified("Fin"), size);
    private static Formula VertexType(Formula i, Formula j) =>
        Seq(FinOf(i), Sp, Times, Sp, FinOf(j));
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Typed(X(name), type), Comma, Sp, Parenthesized(body));
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula LE(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Equivalence(Formula left, Formula right) =>
        new Formula.Logic(Parenthesized(left), FormulaLogicOperator.Iff, Parenthesized(right));
    private static Formula Implication(Formula left, Formula right) =>
        new Formula.Logic(Parenthesized(left), FormulaLogicOperator.Implies, Parenthesized(right));
    private static Formula Conjunction(Formula left, Formula right) =>
        new Formula.Logic(Parenthesized(left), FormulaLogicOperator.And, Parenthesized(right));
}
