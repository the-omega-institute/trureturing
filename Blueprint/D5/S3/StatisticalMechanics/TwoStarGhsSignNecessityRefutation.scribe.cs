using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics;

internal sealed class TwoStarGhsSignNecessityRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/StatisticalMechanics/TwoStarGhsSignNecessityRefutation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/StatisticalMechanics/bianchicolletmagnanini2022ghs");

    public DocumentDefinition Create()
    {
        Formula n = F.Id("n");
        Formula edgeType = Seq(F.Id("E"), Underscore, Grp(n));
        Formula reals = Seq(Mathbb, Grp(F.Id("R")));
        Formula a = F.Id("a");
        Formula h = F.Id("h");
        Formula i = F.Id("i");
        Formula j = F.Id("j");
        Formula k = F.Id("k");

        Formula wedgeSymmetry = All("i", edgeType, All("j", edgeType,
            Implies(Apply(F.Id("W"), i, j),
                Equal(Apply(a, i, j), Apply(a, j, i)))));
        Formula cumulants = All("i", edgeType, All("j", edgeType, All("k", edgeType,
            Le(Apply(Seq(F.Id("u"), Underscore, Grp(D(3))), i, j, k), D(0)))));
        Formula parameters = new Formula.Logic(
            All("i", edgeType, All("j", edgeType, Le(D(0), Apply(a, i, j)))),
            FormulaLogicOperator.And, All("i", edgeType, Le(D(0), Apply(h, i))));
        Formula hypothesis = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, n);
        Formula statement = All("n", Seq(Mathbb, Grp(F.Id("N"))),
            Implies(hypothesis, All("a", Arrow(edgeType, Arrow(edgeType, reals)),
                All("h", Arrow(edgeType, reals),
                    Implies(wedgeSymmetry, Implies(cumulants, parameters))))));
        Formula claim = Seq(Operatorname, Grp(Seq(F.Id("TwoStarGhsSignNecessityRefutation"),
            Dot, F.Id("claim"))));
        Formula definition = new Formula.Logic(claim, FormulaLogicOperator.Iff, statement);

        return DocumentDefinition.Create(ScribeNode.Create(
            "A generalized two-star model with negative wedge interactions satisfies GHS.",
            H("Negative wedge interactions can satisfy the two-star GHS inequality"),
            Blocks(
                Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Module + ".claim"),
                    H("The necessity question in Remark 3.11"),
                    StatementSource.FromAuthor(Disp(definition)), AssessedProvenance.FromRepo(Source),
                    Blocks(
                        Paragraph(Text("The ordered endpoint subtype represents the edges of the complete "
                            + "graph on n vertices. The predicate W(i,j) says two distinct edges share a vertex. "
                            + "The question asks whether all third cumulants being nonpositive forces "
                            + "all interaction entries and fields to be nonnegative.")),
                        Paragraph(Text("The energy is the sum of field terms h(i)x(i) plus the sum of "
                            + "interaction terms a(i,j)x(i)x(j) over ordered wedges divided by 2n. "
                            + "The Gibbs weight is the exponential of this energy divided by the sum of "
                            + "exponentials over all Boolean edge configurations. The third Ursell function "
                            + "is the triple moment minus the three products of a marginal and its "
                            + "complementary pair moment, plus twice the product of the three marginals. "
                            + "The triple of indices may repeat an edge."))),
                    DescribeRole.Definition),
                Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Module + ".result"),
                    H("A counterexample on three vertices"),
                    StatementSource.FromAuthor(Disp(new Formula.Not(claim))), AssessedProvenance.FromRepo(Source),
                    Blocks(
                        Paragraph(Text("Set n to three, every interaction entry to −1 and every field to 1/3. "
                            + "With normalized ordered interaction matrix J, the energy change "
                            + "under complementation is the sum of (h(i) + half the row sum of J) "
                            + "times (1 − 2x(i)). The row sum is −2/3 at each edge, so the energy "
                            + "change vanishes.")),
                        Paragraph(Text("Complementing every edge preserves the Gibbs law and negates each "
                            + "centered edge indicator. The third cumulant is the expectation of a product "
                            + "of three such indicators, so it is zero, including when indices repeat. "
                            + "For instance, the two edges {0,1} and {0,2} form a wedge with coefficient −1."))),
                    DescribeRole.Theorem))));
    }

    private static Formula Apply(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Arrow(Formula domain, Formula range) => new Formula.TypeArrow(domain, range);
    private static Formula Implies(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);
    private static Formula Equal(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
}
