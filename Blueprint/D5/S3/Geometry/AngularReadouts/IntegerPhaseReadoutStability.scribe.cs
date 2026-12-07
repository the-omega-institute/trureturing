using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AngularReadouts;

internal sealed class IntegerPhaseReadoutStabilityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The inverse matrix's maximum absolute row sum gives the sharp recovery factor on a finite phase torus.",
        H("Sharp Stability of Integer Phase Readouts"),
        Blocks(
            Paragraph(Text(
                "Use the unit-period additive circle with its geodesic distance in turns. "
                + "The distance between tuples is the maximum coordinate distance. An integer matrix acts "
                + "by taking the integer-weighted sum of the input phases in each row.")),
            Describe.Lean(
                DescribeId.Create("integer-inverse-on-phase-tuples"),
                DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/IntegerPhaseReadoutStability.readout_leftInverse"),
                H("The integer inverse acts on phase tuples"),
                StatementSource.FromAuthor(InverseStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For integer square matrices A and B on the same finite index type, assume BA is the "
                    + "identity. The variable x ranges over every phase tuple. "
                    + "The quotient map commutes with addition and integer scalar multiplication. "
                    + "Lift a phase tuple to a real vector, apply the two matrices and use their product identity "
                    + "before projecting. With the reverse product identity, the same law makes every observed "
                    + "tuple attainable."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("least-inverse-distance-factor"),
                DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/IntegerPhaseReadoutStability.sharp_inverse_bound"),
                H("The maximum absolute row sum is the least recovery factor"),
                StatementSource.FromAuthor(SharpStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Assume AB and BA are both the identity. Write K for the maximum absolute row "
                        + "sum of B and n for the size of the index type. The first line states that K is the "
                        + "least element of the displayed set. "
                        + "In the second line, the observed distance to zero uses the zero observation. "
                        + "That line gives an attaining tuple when the index type is nonempty. "
                        + "All tuple variables range over the phase torus, and c ranges over the reals.")),
                    Paragraph(Text(
                        "Lift each observed difference to its shortest real representative. Applying the integer "
                        + "inverse gives a lift of the input difference. The real matrix infinity norm bounds its "
                        + "maximum coordinate norm, and projection to the torus can only decrease that norm.")),
                    Paragraph(Text(
                        "In positive dimension, choose a row with maximal absolute sum and a vector of coordinate "
                        + "signs for that row, taking the positive sign at zero entries. Multiply the vector by a "
                        + "positive scalar small enough that it and its image under the inverse have all coordinates "
                        + "in the closed interval from minus one half to one half. The chosen row attains the norm "
                        + "bound. Applying the inverse to the projected vector gives an input whose observation is "
                        + "the projected vector. This input and zero attain the recovery factor at positive observed "
                        + "distance. In dimension zero the row supremum and the least nonnegative factor are zero."))),
                DescribeRole.Theorem))));

    private static Formula InverseStatement()
    {
        var x = F.Id("x");
        return Disp(Seq(Forall, Sp, x, Comma, Quad, Sp, F.Id("B"), Open, F.Id("A"), x, Close, Sp, Eq, Sp, x));
    }

    private static Formula Dist(Formula x, Formula y) =>
        Seq(F.Id("d"), Open, x, Comma, Sp, y, Close);

    private static Formula Observed(Formula x) => Seq(F.Id("A"), x);

    private static Formula SharpStatement()
    {
        var x = F.Id("x");
        var y = F.Id("y");
        var c = F.Id("c");
        var k = F.Id("K");
        var zero = D(0);
        var constants = Seq(OpenBrace, c, Sp, Mid, Sp, zero, Leq, Sp, c, Sp, Land, Sp,
            Forall, Sp, x, Comma, y, Comma, Sp, Dist(x, y), Leq, Sp,
            c, Sp, Dist(Observed(x), Observed(y)), CloseBrace);
        var observedDistance = Dist(Observed(x), zero);
        return Disp(Seq(Begin, Grp(F.Id("gathered")),
            F.Id("K"), Sp, Eq, Sp, Min, Quad, Sp, constants, RowBreak,
            zero, Lt, F.Id("n"), Sp, Rightarrow, Sp,
            Open, Exists, Sp, x, Comma, Quad, zero, Lt, observedDistance, Sp, Land, Sp,
            Dist(x, zero), Eq, k, Sp, observedDistance, Close,
            End, Grp(F.Id("gathered"))));
    }
}
