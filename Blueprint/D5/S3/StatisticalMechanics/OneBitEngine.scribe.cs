using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics;

internal sealed class OneBitEngineDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/StatisticalMechanics/OneBitEngine.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two memory states are necessary and sufficient for a uniform improvement at every aligned length.",
        H("The minimum persistent memory budget"),
        Blocks(
            Paragraph(Text(
                "For alphabet size d, each segment contains q aligned p-letter words, m = qp. "
                + "Let H denote empirical word entropy across J segments, h(b) single-segment "
                + "entropy, using natural logarithms and 0 ln 0 = 0. "
                + "Set M = dᵐ, S is the sum of exp(−qh(b)) over all segments b.")),
            Paragraph(Text(
                "Each stage acts on the segment and its own persistent coordinate. "
                + "Its generator Q has nonnegative off-diagonal rates, zero row sums and "
                + "detailed balance with weights exp(−E) for dimensionless energy E. "
                + "The kernel exp(tQ), t ≥ 0, preserves inactive coordinates. "
                + "Expected total work W sums outgoing minus incoming energies. "
                + "Segment replacement retains memory and pays nothing.")),
            Paragraph(Text(
                "admitsImprovement(d,p,q,c) requires a nonempty finite cascade with positive "
                + "coordinate sizes whose product is at most c. Fix all stages, times, "
                + "initial joint probability law and ε > 0 before every positive J and "
                + "every deterministic tape. Require "
                + "ln d − H/p − W/(mJ) ≤ ln(S)/m − ε.")),
            Describe.Lean(DescribeId.Create("minimum-budget"),
                DeclarationHandle.Create(Prefix + "minimum_budget"),
                H("Two is the least feasible natural cap"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "IsLeast means feasibility at two and no smaller feasible cap. "
                        + "Zero excludes every positive product. At cap one, backward Jensen "
                        + "and detailed balance bound the sum of exp(W(b)) over single segments b by M for J = 1. "
                        + "With π(b) = exp(−qh(b))/S, some W(b) ≤ ln(Mπ(b)), "
                        + "precluding strict improvement.")),
                    Paragraph(Text(
                        "Use one initially false bit followed by finite singleton refresh stages. "
                        + "Label a segment true exactly when all q aligned words are the all-zero word. Let r be the "
                        + "smaller π-class mass, 0 < r ≤ 1/2, and τ = r/(1000q). "
                        + "The finite-time bit transition and telescoping memory penalty give "
                        + "W ≥ ∑ⱼ ln(Mπ(bⱼ)) + (J−k)τr/300 − 3kτ − Jτr/600, "
                        + "where bⱼ are input segments and k is the minority count. "
                        + "Either majority works in ties. The engine is fixed independently of the tape. "
                        + "The proof chooses a majority label after seeing the tape.")),
                    Paragraph(Text(
                        "Empirical entropy supplies "
                        + "q(JH − ∑ⱼ h(bⱼ)) ≥ k/(4q) ≥ k(3τ + τr/300), "
                        + "including k = 0. Division by mJ leaves the uniform margin "
                        + "ε = τr/(600m) = r²/(600000q²p) > 0. "
                        + "The coordinate product is two, hence every cap at least two suffices."))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var d = F.Id("d");
        var p = F.Id("p");
        var q = F.Id("q");
        var feasible = new Formula.Apply(F.Id("admitsImprovement"), [d, p, q]);
        var least = new Formula.Apply(F.Id("IsLeast"), [feasible, D(2)]);
        var body = Implies(Le(D(2), d),
            Implies(Lt(D(0), p), Implies(Lt(D(0), q), least)));
        return Disp(All("d", All("p", All("q", body))));
    }

    private static Formula All(string name, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name),
            Seq(Mathbb, Grp(F.Id("N"))), body);

    private static Formula Lt(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThan, b);

    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);

    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
