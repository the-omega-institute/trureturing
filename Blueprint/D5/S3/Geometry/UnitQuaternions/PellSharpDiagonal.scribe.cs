using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class PellSharpDiagonalDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/UnitQuaternions/PellSharpDiagonal.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rational quaternion half-turns attain the exact signed diagonal reading −1/H² at arbitrarily large least heights H.",
        H("Sharp diagonal readings from Pell half-turns"),
        Blocks(
            Definition("diagonalReading", "diagonal-reading", "Signed diagonal reading",
                "Write F(q) for diagonalReading(q). In the rational Hamilton quaternions the vector "
                + "v = (1,1,1) is represented by i+j+k. Form the Hamilton product q(i+j+k)q̄, "
                + "where q̄ negates the three imaginary coordinates. The dot product with v is "
                + "the sum of the i, j and k coordinates of that product. For unit q, q̄ is the "
                + "inverse of q, so this is the signed dot product of v with its rotated image."),
            Definition("pureRotor", "pure-rotor", "Pure quaternion with a supplied denominator",
                "For integers H, x, y and z, pureRotor(H,x,y,z) has real coordinate zero and "
                + "imaginary coordinates x/H, y/H and z/H. Lean's rational division gives zero "
                + "in these coordinates when H = 0. The quantity normSq(q) is the sum of the "
                + "squares of its four coordinates."),
            Definition("Clears", "clearing-integer", "Integers that clear the coordinates",
                "Clears(k,q) means that multiplying each of the four rational coordinates of q "
                + "by the integer k gives an integer. The least positive such k is the height of q."),
            Describe.Lean(
                DescribeId.Create("unbounded-pell-rotors"),
                DeclarationHandle.Create(Prefix + "unbounded_pell_rotors"),
                H("Arbitrarily large least heights attain H²F = −1"),
                StatementSource.FromAuthor(F.Disp(UnboundedFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Set S = x+y+z and q = pureRotor(H,x,y,z). The bound N is natural and "
                        + "is included in the integers for the comparison N < H. The product H²F(q) "
                        + "is taken in the rationals.")),
                    Paragraph(Text(
                        "Start with (z,h) = (0,0) and put S = 3z+1 and H = 2h+1. One step replaces "
                        + "(z,h) by (49z+40h+36, 60z+49h+44), or equivalently (S,H) by "
                        + "(49S+60H, 40S+49H). On 2S+H√6 this is multiplication by the norm-one "
                        + "unit 49+20√6 = (5+2√6)². Thus the orbit is (2+√6)(5+2√6)²ⁿ for "
                        + "n ≥ 0, preserving the norm −2 and hence 2S²−3H² = −1. The step keeps "
                        + "z nonnegative and increases h by at least one. After N steps h ≥ N, "
                        + "so H = 2h+1 > N.")),
                    Paragraph(Text(
                        "Take x = z+h+1 and y = z−h. Their sum with z is S, and "
                        + "6(x²+y²+z²−H²) = 2S²−3H²+1 = 0. Hence the axis vector "
                        + "u = (x,y,z)/H has unit length. Hamilton conjugation by its pure unit "
                        + "quaternion sends v to 2(u·v)u−v, the half-turn about u. Dotting with "
                        + "v gives F(q) = 2(S/H)²−3, so H²F(q) = 2S²−3H² = −1.")),
                    Paragraph(Text(
                        "Multiplication by H gives the integral coordinates (0,x,y,z). If k also "
                        + "clears q, write its three scaled imaginary coordinates as b, c and d. "
                        + "Then kS = H(b+c+d), and the Pell identity yields "
                        + "k = H(3kH−2S(b+c+d)). Thus H divides every clearing integer and is the "
                        + "least positive one.")),
                    Paragraph(Text(
                        "For any rational unit quaternion cleared by a positive integer H, "
                        + "the Hamilton product of Hq, i+j+k and the conjugate of Hq has integer "
                        + "coordinates. Thus H²F(q) is an integer and every nonzero reading has "
                        + "magnitude at least 1/H². These half-turns attain that magnitude with "
                        + "F(q) = −1/H² at their least positive heights."))),
                DescribeRole.Theorem))));

    private static DocumentBlock.Describe Definition(string name, string id, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static Formula UnboundedFormula()
    {
        var bound = Id("N");
        var height = Id("H");
        var x = Id("x");
        var y = Id("y");
        var z = Id("z");
        var k = Id("k");
        var rotor = Call("pureRotor", height, x, y, z);
        var integers = new Formula.Integers();
        var naturals = F.Seq(F.Mathbb, F.Grp(F.Id("N")));
        var minusOne = new Formula.Negate(Num(1));
        var aboveBound = new Formula.Relation(bound, FormulaRelationOperator.LessThan, height);
        var pell = Equal(Subtract(Multiply(Num(2), Square(Add(Add(x, y), z))),
            Multiply(Num(3), Square(height))), minusOne);
        var unit = Equal(Call("normSq", rotor), Num(1));
        var reading = Equal(Multiply(Square(height), Call("F", rotor)), minusOne);
        var divides = new Formula.Relation(height, FormulaRelationOperator.Divides, k);
        var leastHeight = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("k"),
            integers, new Formula.Logic(Call("Clears", k, rotor), FormulaLogicOperator.Implies, divides));

        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("N"), naturals,
            new Formula.BindMany(FormulaQuantifier.Exists,
                [
                    new Formula.BoundVariable(FormulaIdentifier.Create("H"), integers),
                    new Formula.BoundVariable(FormulaIdentifier.Create("x"), integers),
                    new Formula.BoundVariable(FormulaIdentifier.Create("y"), integers),
                    new Formula.BoundVariable(FormulaIdentifier.Create("z"), integers),
                ],
                And(aboveBound, And(pell, And(unit, And(reading,
                    And(Call("Clears", height, rotor), leastHeight)))))));
    }

    private static Formula Square(Formula value) => new Formula.Power(value, Num(2));

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
}
