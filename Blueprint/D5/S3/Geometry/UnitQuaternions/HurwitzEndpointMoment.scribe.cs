using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class HurwitzEndpointMomentDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment.";
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Lt(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.LessThan, y);
    private static Formula Logic(Formula x, FormulaLogicOperator operation, Formula y) =>
        new Formula.Logic(x, operation, y);
    private static Formula PiOver(int n) => new Formula.Fraction(F.Pi, Num(n));
    private static Formula Invariance()
    {
        Formula word = Id("w"), vector = Id("v");
        return All("w", Call("List", Id("Gate")), All("v", Id("H"),
            Equal(Call("moment", Call("run", word, vector)), Call("moment", vector))));
    }
    private static Formula Coincidence()
    {
        Formula n = Id("n"), a = Id("a");
        Formula interval = Logic(Lt(Num(0), a), FormulaLogicOperator.And, Lt(a, PiOver(4)));
        Formula answer = Logic(Call("coincides", n, Call("tan", a)), FormulaLogicOperator.Iff, Equal(a, PiOver(8)));
        return All("n", Call("Option", Id("N")), All("a", Id("R"),
            Logic(interval, FormulaLogicOperator.Implies, answer)));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A sixth moment of the Hurwitz units distinguishes two quaternion routes throughout the open interval except at one attainable angle.",
        H("A sixth moment detects native gate endpoint coincidence"),
        Blocks(
            Describe.Lean(DescribeId.Create("bits"), DeclarationHandle.Create(Prefix+"Address"),
                H("Address coordinates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An address is a triple of bits in i,j,k order."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gate"), DeclarationHandle.Create(Prefix+"Gate"),
                H("Native gate alphabet"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A gate is an ordered pair of addresses, acting on the left and right."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("sign"), DeclarationHandle.Create(Prefix+"sign"),
                H("Sign convention"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A set bit gives the real sign +1 and a clear bit gives −1."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("addresses"), DeclarationHandle.Create(Prefix+"unit"),
                H("The eight native addresses"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An address gives three independent signs in i,j,k order. Its real coordinate is one half, and each imaginary coordinate is the associated sign divided by two."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("words"), DeclarationHandle.Create(Prefix+"run"),
                H("Bilateral gate words"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A letter selects two addresses L and R and sends v to L v conjugate(R). The 64 letters act in chronological order. The empty word fixes its input."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("moment"), DeclarationHandle.Create(Prefix+"moment"),
                H("Sixth moment of the 24 doubled units"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Sum the sixth powers of the real scalar projections onto the eight doubled signed coordinate axes and the sixteen four-coordinate sign vectors. Opposite directions give equal contributions."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("invariant"), DeclarationHandle.Create(Prefix+"native_word_moment"),
                H("The sixth moment is invariant under every native word"), StatementSource.FromAuthor(Invariance()),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Here H denotes all real Hamilton quaternions. Let e₁,e₂,e₃ be the first three elementary symmetric functions of the four squared coordinates. Expanding the sum over the directions gives 144e₁³ − 192e₁e₂ + 1152e₃. Left multiplication by each of the eight addresses and right multiplication by each conjugate preserve this polynomial. Induction gives the identity for an arbitrary finite word."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("broken"), DeclarationHandle.Create(Prefix+"broken"),
                H("Broken endpoint numerator"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Put t = tan(a) and A = 1+t². For a hidden sign e, the numerator is (1, e t, e t, t²). Its normalized endpoint is the numerator divided by A."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("direct"), DeclarationHandle.Create(Prefix+"direct"),
                H("Direct endpoint numerator"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a hidden sign f, the direct numerator is (A, −f t A, f t(1−3t²), t²(3−t²)). Its normalized endpoint is the numerator divided by A²."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("meeting"), DeclarationHandle.Create(Prefix+"coincides"),
                H("Equality after independent gate words"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each route chooses its own hidden sign and its own word. With length none, both words have arbitrary finite lengths. With length some k, both words must have k+1 letters. The angle is the same on both routes."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("angle"), DeclarationHandle.Create(Prefix+"native_coincidence_iff"),
                H("The unique interior coincidence angle"), StatementSource.FromAuthor(Coincidence()),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("With 0 < t < 1, equality of the two endpoints forces equality of their sixth moments. Their cleared difference factors as −1536 t⁶(t−1)²(t+1)²(t²−5)(1+t²)³(t²−2t−1)(t²+2t−1). Only the last factor can vanish. The tangent double-angle formula and strict monotonicity give a = π/8.")),
                    Paragraph(Text("At that angle take the negative broken sign with imaginary address signs (++−,−++) and the positive direct sign with (−−−,−−+). Direct substitution gives equality after one letter on each route. Appending k identical letters to both sides gives every prescribed positive common length."))), DescribeRole.Theorem))));
}
