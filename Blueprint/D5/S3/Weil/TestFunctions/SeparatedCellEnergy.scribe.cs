using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.TestFunctions;

internal sealed class SeparatedCellEnergyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Separated support cells give a radial energy floor independent of their number and diameter.",
        H("Separated cells and exterior energy"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("separated-cell-energy-lower"),
                DeclarationHandle.Create("D5/S3/Weil/TestFunctions/SeparatedCellEnergy.separated_cell_energy_lower"),
                H("A uniform lower bound from cell separation"),
                StatementSource.FromAuthor(TheoremStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let C be a finite set of real centers whose distinct elements are separated "
                        + "by at least h, with h positive. A measurable complex source f vanishes "
                        + "outside the union of the closed intervals [c-e,c+e], with any real halfwidth e. "
                        + "For every antitone nonnegative extended radial kernel k, its "
                        + "full symmetric Dirichlet energy is at least four times the nonnegative part "
                        + "of 1-2e/h, the one-sided radial tail beyond e, and the extended squared mass of f. "
                        + "Negative halfwidth gives empty support and a zero source; for 2e>h the "
                        + "coefficient is zero. The geometric estimate is effective when 0≤2e<h.")),
                    Paragraph(Text(
                        "In the geometric range 0≤2e≤h, fix a point in one occupied cell. "
                        + "On either exterior ray, assign every "
                        + "other occupied interval of length 2e to the final segment of a block of "
                        + "length h. Separation makes the full blocks disjoint. Antitonicity compares "
                        + "the kernel integral on each retained prefix with the integral on its final "
                        + "segment. Sum only these finitely many blocks, and retain the uncovered "
                        + "remainder of the ray. This yields the fraction 1-2e/h of each ray tail. "
                        + "The two source-cell offsets give a tail sum at least twice the tail beyond e. "
                        + "Endpoint changes are null; no infinite integral is subtracted. "
                        + "The finite-integral block comparison is a constant-weight case of "
                        + "Steffensen’s inequality, as stated in Pečarić, Perušić Pribanić and "
                        + "Smoljak Kalamir, Theorem 1.1, doi:10.1186/s13660-015-0702-8. "
                        + "Here the block argument is carried out directly in extended nonnegative arithmetic.")),
                    Paragraph(Text(
                        "The same actual source f enters both the mass and the pair energy. "
                        + "Retaining the support times its complement and its complement times the "
                        + "support supplies a further factor two. No square-integrability or "
                        + "finite-energy assumption is required, and singular kernels may have "
                        + "infinite value at the origin. The estimate has no dependence on the number "
                        + "or total diameter of cells and assumes no Riemann hypothesis. It is a "
                        + "support-restricted energy estimate; complete Weil positivity also requires "
                        + "the native gamma normalization, prime and pole terms, and all-test positivity "
                        + "does not follow from this restricted family."))),
                DescribeRole.Theorem)),
        []));

    private static Formula TheoremStatement()
    {
        Formula k = F.Id("k"), centers = F.Id("C"), h = F.Id("h"), e = F.Id("e");
        Formula f = F.Id("f"), c = F.Id("c"), d = F.Id("d"), x = F.Id("x"), t = F.Id("t");
        Formula separated = ForAll([Bound("c", Call("Real")), Bound("d", Call("Real"))],
            Implies(All(Member(c, centers), Member(d, centers),
                new Formula.Relation(c, FormulaRelationOperator.NotEqual, d)),
                Le(h, Call("abs", Subtract(c, d)))));
        Formula occupied = Exists([Bound("c", Call("Real"))],
            All(Member(c, centers), Member(x, Call("Icc", Subtract(c, e), Add(c, e)))));
        Formula support = ForAll([Bound("x", Call("Real"))],
            Implies(new Formula.Not(occupied),
                new Formula.Relation(Apply(f, x), FormulaRelationOperator.Equal, D(0))));
        Formula tail = Call("lintegral", Call("restrict", Call("volume"), Call("Ioi", e)),
            Seq(Open, t, Colon, Sp, Call("Real"), Sp, Mapsto, Sp,
                Apply(k, Call("nnnorm", t)), Close));
        Formula factor = Call("ofReal", Subtract(D(1), new Formula.Fraction(Multiply(D(2), e), h)));
        Formula lower = Multiply(Multiply(Multiply(D(4), factor), tail), Call("mass", f));
        Formula assumptions = All(Call("Antitone", k), Lt(D(0), h),
            separated, Call("Measurable", f), support);
        return Disp(ForAll([
            Bound("k", new Formula.TypeArrow(Call("NNReal"), Call("ENNReal"))),
            Bound("C", Call("Finset", Call("Real"))), Bound("h", Call("Real")),
            Bound("e", Call("Real")),
            Bound("f", new Formula.TypeArrow(Call("Real"), Call("Complex")))],
            Implies(assumptions, Le(lower, Call("energy", k, f)))));
    }

    private static Formula.BoundVariable Bound(string name, Formula type) =>
        new(FormulaIdentifier.Create(name), type);
    private static Formula ForAll(Formula.BoundVariable[] variables, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll, [.. variables], body);
    private static Formula Exists(Formula.BoundVariable[] variables, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.Exists, [.. variables], body);
    private static Formula Apply(Formula f, Formula x) => new Formula.Apply(f, [x]);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Add(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Subtract(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Member(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.MemberOf, right);
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula All(params Formula[] clauses)
    {
        Formula result = clauses[^1];
        for (int i = clauses.Length - 2; i >= 0; --i)
            result = new Formula.Logic(clauses[i], FormulaLogicOperator.And, result);
        return result;
    }
}
