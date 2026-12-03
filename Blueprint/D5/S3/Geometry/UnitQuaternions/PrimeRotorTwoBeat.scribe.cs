using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class PrimeRotorTwoBeatDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat.";

    private static Formula Statement()
    {
        Formula s = Id("s"), b = Id("b");
        Formula Scaled(int numerator, int denominator, Formula bit) =>
            Multiply(new Formula.Negate(new Formula.Fraction(Num(numerator), Num(denominator))), Call("sign", bit));
        Formula triple = Call("triple", Num(2), Scaled(48,25,Call("forward",s)), Scaled(3,5,b));
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("s"), Id("Setting"),
            new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("b"), Id("Bool"),
                Equal(Call("observe",s,b),triple)));
    }

    private static DocumentBlock.Describe Definition(string name, string id, string title, string body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(body))),
            DescribeRole.Definition);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Starting at 1, i, j or k, two consecutive lifted frames determine which of the four steps ±z and ±conj(z) was used, for z=(−3+4k)/5.",
        H("Direction and lift of a rational rotor from two frames"), Blocks(
            Definition("sign", "sign", "Signed bits", "True denotes +1 and false denotes −1."),
            Definition("step", "step", "Four unit generators", "The quaternion 1+2k has squared norm five. Its square divided by five is z=(−3+4k)/5. The direction selects z or its conjugate and the lift multiplies the result by +1 or −1."),
            Definition("basis", "basis", "Fixed initial frame", "The four bit pairs select 1, i, j, and k in lexicographic order."),
            Definition("frames", "frames", "Adjacent lifted frames", "For initial frame h and the selected generator g, the ordered frames are h times consecutive powers of g, with exponents m and m+1."),
            Definition("position", "position", "Rotated spatial diagonal", "Left multiplication by q and right multiplication by its conjugate rotate the pure quaternion i+j+k when q has unit norm."),
            Definition("readings", "readings", "Three rational observations", "For positions X and Y, measure the squared horizontal radius of X, the signed horizontal determinant of X and Y times the height of X, and the scalar part of the first conjugated lift times the second lift."),
            Definition("Setting", "setting", "Observation setting", "A setting records the initial frame, direction bit and natural observation time."),
            Definition("observe", "observe", "Readings for a lift", "Select the lift bit while holding the initial frame, direction and time fixed, then read the corresponding pair of frames."),
            Describe.Lean(DescribeId.Create("recovery"), DeclarationHandle.Create(Prefix+"two_beat_sign_readings"),
                H("Two readings distinguish both signs"), StatementSource.FromAuthor(Statement()), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Write δ for the direction sign and σ for the lift sign. The three entries are 2, −48δ/25 and −3σ/5. Thus the signed horizontal determinant multiplied by the first height identifies δ and the relative scalar identifies σ. The scalar determines the central sign of the relative step. Simultaneously negating both frames preserves that scalar. Recovering σ requires access to their relative lift.")),
                    Paragraph(Text("For an axial power a+bk, its squared norm w equals one by induction. For an axial generator c+dk, quaternion multiplication gives the three entries 2w², 4cdw³, and cw. Left multiplication by i or j reverses both height and horizontal orientation. Their product keeps the same sign. Substitution of c=−3σ/5 and d=4σδ/5 gives the readings."))), DescribeRole.Theorem))));
}
