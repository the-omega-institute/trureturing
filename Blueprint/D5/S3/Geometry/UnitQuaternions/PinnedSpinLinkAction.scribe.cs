using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class PinnedSpinLinkActionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/PinnedSpinLinkAction";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fixed five-face spin-link action has a unique minimizing triple of physical rotations.",
        H("The fixed five-face spin-link minimum"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fixed-five-face-spin-link-minimum"),
                DeclarationHandle.Create(Module + ".fixedAction3432_global_minimum"),
                H("Sharp action and equality"),
                StatementSource.FromAuthor(Disp(MinimumStatement())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take I to be the quaternion identity and J the imaginary unit in the j coordinate. "
                        + "The pins are A = (3I + 4J)/5 and B = (-3I + 4J)/5. The state s consists of "
                        + "three arbitrary unit-quaternion lifts u, v, w. Traversing p and then reversing q "
                        + "gives the loop lift q⁻¹p. Its squared-overlap defect is "
                        + "D(p,q) = 1 − Re(q⁻¹p)² = 1 − ⟨p,q⟩².")),
                    Paragraph(Text(
                        "Read E(s) as fixedAction3432 s. In face order f01, f02, f12, f13, f24 it is "
                        + "D(u,v) + D(u,w) + (425/336)D(v,w) + (625/429)D(v,A) + D(w,B). "
                        + "The lifts u₀ = (I + 7J)/√50, v₀ = (7I + 24J)/25 and w₀ = J "
                        + "give the respective unweighted defects 1/50, 1/50, 49/625, 1936/15625 and 9/25. "
                        + "The relation p ∼ q means p = q or p = −q. Each sign is independent.")),
                    Paragraph(Text(
                        "Write d = arccos |⟨v,w⟩| and δ = arccos(7/25). For 0 ≤ d ≤ δ the ordered pin-arc "
                        + "comparison gives the reduced lower bound C(1,1;d) + (425/336) sin² d "
                        + "+ C(625/429,1;δ − d), where C is the weighted split minimum. The reduced action "
                        + "decreases strictly up to arccos(24/25) and increases strictly after it. "
                        + "At that interior separation the short-arc equality theorem forces the three "
                        + "witness rotations. For d > δ the middle term alone exceeds 204/175."))),
                DescribeRole.Theorem))));

    private static Formula MinimumStatement()
    {
        var state = F.Id("s");
        var value = new Formula.Apply(F.Id("E"), [state]);
        var minimum = new Formula.Fraction(Num(10603), Num(15600));
        var signs = new Formula.Logic(SignClass("u", state), FormulaLogicOperator.And,
            new Formula.Logic(SignClass("v", state), FormulaLogicOperator.And, SignClass("w", state)));
        var equality = new Formula.Relation(value, FormulaRelationOperator.Equal, minimum);
        var bound = new Formula.Relation(minimum, FormulaRelationOperator.LessThanOrEqual, value);
        var equalityCriterion = new Formula.Logic(equality, FormulaLogicOperator.Iff, signs);
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("s"), F.Id("PathLifts"),
            new Formula.Logic(bound, FormulaLogicOperator.And, equalityCriterion));
    }

    private static Formula SignClass(string lift, Formula state)
    {
        var actual = new Formula.Apply(F.Id(lift), [state]);
        var witness = new Formula.Subscript(F.Id(lift), Num(0));
        return new Formula.Logic(
            new Formula.Relation(actual, FormulaRelationOperator.Equal, witness),
            FormulaLogicOperator.Or,
            new Formula.Relation(actual, FormulaRelationOperator.Equal, new Formula.Negate(witness)));
    }
}
