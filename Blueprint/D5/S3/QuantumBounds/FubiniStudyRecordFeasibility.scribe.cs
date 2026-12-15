using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds;

internal sealed class FubiniStudyRecordFeasibilityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/QuantumBounds/FubiniStudyRecordFeasibility.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A scalar cutoff decides heterogeneous angle budgets for records sharing a unit anchor.",
        H("Simultaneous Fubini–Study record budgets"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-record-overlap-bound"),
                DeclarationHandle.Create(Owner + "weighted_record_overlap_bound"),
                H("The weighted anchor-overlap bound"),
                StatementSource.FromAuthor(Disp(WeightedBound())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take unit vectors a and v(i) in a complex inner product space, indexed by a finite type. "
                    + "The nonnegative thresholds c(i) are at most the corresponding anchor-overlap moduli. The weights w(i) are nonnegative. "
                    + "Every pair of distinct records has overlap modulus at most γ. "
                    + "Rephase the records independently to make their anchor overlaps nonnegative real. "
                    + "Cauchy–Schwarz bounds the weighted overlap by the norm of the weighted sum. "
                    + "The diagonal terms in the squared norm use unit length. The other terms use the cap γ."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("record-overlap-feasibility"),
                DeclarationHandle.Create(Owner + "record_overlap_feasibility"),
                H("The exact cutoff for unequal budgets"),
                StatementSource.FromAuthor(Disp(Feasibility())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let 0 ≤ γ < 1 and let c(i) lie in the unit interval for all n records. "
                        + "The unique cutoff t in that interval balances (1 − γ)t with the sum "
                        + "of the excess thresholds multiplied by γ. A configuration exists precisely "
                        + "when the clipped weighted sum in the formula is at most one. "
                        + "The ambient complex dimension is max(1,n) and includes a unit anchor for the empty family.")),
                    Paragraph(Text(
                        "Set w(i) = max(c(i) − t,0)/(1 − γ). The cutoff equation turns the upper "
                        + "quadratic bound evaluated at w into the clipped weighted sum itself. "
                        + "The converse uses a family with Gram matrix (1 − γ)I + γ11ᵀ. "
                        + "Its weighted sum has squared norm equal to the clipped weighted sum "
                        + "and overlap max(c(i),t) with record i. Normalize the sum when it is nonzero. "
                        + "When the sum vanishes, every threshold vanishes and a coordinate unit vector is an anchor."))),
                DescribeRole.Theorem))));

    private static Formula WeightedBound()
    {
        var gamma = GammaLower;
        var index = Iota;
        var i = F.Id("i");
        var ci = App("c", i);
        var wi = App("w", i);
        var left = Square(Total(index, Mul(ci, wi)));
        var right = Add(
            Mul(Par(Sub(D(1), gamma)), Total(index, Square(wi))),
            Mul(gamma, Square(Total(index, wi))));
        var j = F.Id("j");
        var a = F.Id("a");
        var vi = App("v", i);
        var vj = App("v", j);
        var premises = And(Relation(Norm(a), Eq, D(1)),
            And(All("i", index, Relation(Norm(vi), Eq, D(1))),
                And(All("i", index,
                        And(Relation(D(0), Le, ci), Relation(ci, Le, Norm(Inner(a, vi))))),
                    And(All("i", index, Relation(D(0), Le, wi)),
                        All("i", index, All("j", index,
                            Logic(Relation(i, Neq, j), FormulaLogicOperator.Implies,
                                Relation(Norm(Inner(vi, vj)), Le, gamma))))))));
        return Logic(premises, FormulaLogicOperator.Implies, Relation(left, Le, right));
    }

    private static Formula Feasibility()
    {
        var gamma = GammaLower;
        var t = F.Id("t");
        var i = F.Id("i");
        var j = F.Id("j");
        var a = F.Id("a");
        var n = F.Id("n");
        var index = App("Fin", n);
        var ci = App("c", i);
        var vi = App("v", i);
        var vj = App("v", j);
        var complex = Seq(Mathbb, Grp(F.Id("C")));
        var real = Seq(Mathbb, Grp(F.Id("R")));
        var unitInterval = Seq(OpenBracket, D(0), Comma, D(1), CloseBracket);
        var ambient = App("EuclideanSpace", complex, App("Fin", App("max", D(1), n)));
        var excess = App("max", Sub(ci, t), D(0));
        var d = Sub(D(1), gamma);
        var anchorOverlap = Norm(Inner(a, vi));
        var mutualOverlap = Norm(Inner(vi, vj));
        var separated = All("i", index, All("j", index,
            Logic(Relation(i, Neq, j), FormulaLogicOperator.Implies, Relation(mutualOverlap, Le, gamma))));
        var realization = Bind(FormulaQuantifier.Exists, "a", ambient,
            Bind(FormulaQuantifier.Exists, "v", Seq(index, Sp, To, Sp, ambient),
                And(Relation(Norm(a), Eq, D(1)),
                    And(All("i", index, Relation(Norm(vi), Eq, D(1))),
                        And(All("i", index, Relation(ci, Le, anchorOverlap)), separated)))));
        var cut = Seq(Exists, Bang, Sp, t, Colon, real, Comma, Sp,
            And(Relation(t, InMacro, unitInterval),
                And(Relation(Mul(Par(d), t), Eq, Mul(gamma, Total(index, excess))),
                    Logic(Relation(Total(index, Mul(ci, new Formula.Fraction(excess, d))), Le, D(1)),
                        FormulaLogicOperator.Iff, realization))));
        var premises = And(Seq(D(0), Sp, Le, Sp, gamma, Sp, Lt, Sp, D(1)),
            All("i", index, Relation(ci, InMacro, unitInterval)));
        return Logic(premises, FormulaLogicOperator.Implies, cut);
    }

    private static Formula Total(Formula index, Formula body) =>
        Seq(F.Sum, Underscore, Grp(F.Id("i"), Sp, InMacro, Sp, index), Par(body));
    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);
    private static Formula All(string name, Formula type, Formula body) =>
        Bind(FormulaQuantifier.ForAll, name, type, body);
    private static Formula App(string name, params Formula[] args) => new Formula.Apply(F.Id(name), [.. args]);
    private static Formula Relation(Formula left, Formula op, Formula right) => Seq(left, Sp, op, Sp, right);
    private static Formula Logic(Formula left, FormulaLogicOperator op, Formula right) =>
        new Formula.Logic(Par(left), op, Par(right));
    private static Formula And(Formula left, Formula right) => Logic(left, FormulaLogicOperator.And, right);
    private static Formula Square(Formula body) => new Formula.Power(Par(body), D(2));
    private static Formula Inner(Formula a, Formula b) => Seq(Langle, Sp, a, Comma, Sp, b, Sp, Rangle);
    private static Formula Norm(Formula body) => Seq(Vert, Sp, body, Sp, Vert);
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula Add(Formula a, Formula b) => Seq(a, Plus, b);
    private static Formula Sub(Formula a, Formula b) => Seq(a, Minus, b);
    private static Formula Mul(Formula a, Formula b) => Seq(a, Sp, Cdot, Sp, b);
}
