using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics;

internal sealed class TwoPulseOrderDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/TwoPulseOrder.";
    private static readonly LibraryNoteRef Switch = LibraryNoteRef.Create("D5/L/HilbertOperators/aslanbas2026entangling");

    private static Formula Square(Formula x) => Seq(x, Caret, Grp(D(2)));
    private static Formula Parens(Formula x) => Seq(Open, x, Close);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact Bloch chords and joint axis and probe optima for two swapped pulses.",
        H("Chapter 11.3 · Comparing the two pulse orders"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("two-pulse-order-geometry"),
                DeclarationHandle.Create(Prefix + "order_geometry"),
                H("The chord for every pure input"),
                StatementSource.FromAuthor(ChordFormula()),
                AssessedProvenance.FromRepo(Switch),
                Blocks(
                    Paragraph(Text("Take quaternion axis parameters u and v and real pulse areas α and β. "
                        + "The physical axes are their imaginary parts, each of squared norm one. "
                        + "The lifts and axis dot products use only these parts, so the scalar parts of u and v are arbitrary. "
                        + "The Hamilton lifts A and B use the cosine and sine of the corresponding half-angles, "
                        + "and the unit imaginary axes make both lifts unit quaternions. "
                        + "Applying A first and then B gives P = BA. Swapping the pulses gives Q = AB. "
                        + "The relative lift C = P̄Q acts in the input frame, and w is its imaginary part. "
                        + "Multiply the endpoint difference QxQ̄ − PxP̄ by P̄ on the left and Q on the right. "
                        + "This gives Cx − xC with the same norm. "
                        + "Its vector part is twice w cross x, which gives the displayed squared chord for every unit pure x.")),
                    Paragraph(Text("A Bloch-sphere probe x is a pure quaternion of norm one. Its unit norm fixes the coefficient "
                        + "of ‖w‖² in the chord formula. A scalar offset leaves the chord unchanged because scalars commute with both lifts. "
                        + "Purity therefore matters for the exact identification of the zero-chord probes with the two Bloch poles when w is nonzero.")),
                    Paragraph(Text("The squared norm of Q − P is 4t, where t is the product of the two squared half-angle "
                        + "sines and one minus the squared axis dot product. Since C is unit, the same norm "
                        + "is 2 − 2 Re C. Thus Re C = 1 − 2t and ‖w‖² = 4t(1 − t), with t in [0, 1]. "
                        + "The maximum squared chord is 16t(1 − t), attained exactly when w · x = 0. "
                        + "When w is nonzero, exactly the two probes x = ±w/‖w‖ have zero chord. "
                        + "The lift is +1 exactly when t = 0 and −1 exactly when t = 1. In both cases every chord is zero.")),
                    Paragraph(Text("In terms of the inputs, C = +1 exactly when sin(α/2) = 0, sin(β/2) = 0, "
                        + "or the squared axis dot product is one. C = −1 exactly when sin²(α/2) = sin²(β/2) = 1 "
                        + "and the axis dot product is zero. The latter case is two half-turns about perpendicular axes.")),
                    Paragraph(Text("For u = i, v = j and α = β = π/2, the input-frame vector is "
                        + "(−i + j + k)/2. The north pole x = k reaches −j under P and +i under Q, so its chord has length "),
                        Math(Seq(Sqrt, Grp(D(2)))), Text(". The input (i + j)/√2 is perpendicular to w "
                        + "and attains the maximum length "), Math(Seq(Sqrt, Grp(D(3)))),
                        Text(". At the zero quaternion x = 0 both outputs are zero, so the squared chord is 0. "
                        + "Substituting x = 0 in the unit-probe formula would give 4(3/4 − 0) = 3.")),
                    Paragraph(Text("Equations (19)–(28), (A6) and (A10) of the cited paper give the relative Pauli "
                        + "coefficient, half-trace and corresponding probe dependence for switch concurrence. "
                        + "Its relative order is C̄ under the convention U = A and V = B. "
                        + "Balanced control gives concurrence equal to half the pure-output chord. "
                        + "PositivePauliClockOrder.order_interference_formula gives the orthogonal-axis half-trace "
                        + "in the clock model, with angles ω times the two durations."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("two-pulse-fixed-area-optimum"),
                DeclarationHandle.Create(Prefix + "fixed_area_optimum"),
                H("Choosing the second axis at fixed areas"),
                StatementSource.FromAuthor(FixedAreaFormula()),
                AssessedProvenance.FromRepo(Switch),
                Blocks(
                    Paragraph(Text("Hold both areas and the first axis parameter u fixed. Its imaginary part u.im is a unit axis, "
                        + "and its scalar part is arbitrary. The bound and equality conditions apply to every v with unit imaginary "
                        + "part and arbitrary scalar part, and every unit pure probe x. The optimization thus ranges over the "
                        + "two unit spheres of v.im and x. The feasibility and attainment witnesses can take v to be unit pure. "
                        + "Let λ be the product of the two squared half-angle sines. "
                        + "For any dot value d in [−1, 1], take a unit pure quaternion z "
                        + "perpendicular to u.im and choose the second axis v = d(u.im) + √(1 − d²) z. "
                        + "The realizable values of t are exactly [0, λ]. The squared chord envelope is the parabola 16t(1 − t), "
                        + "so it peaks at m = min(λ, 1/2) on the feasible interval.")),
                    Paragraph(Text("If λ is zero, all admissible axis–probe pairs are optimal. For 0 < λ ≤ 1/2, the second axis "
                        + "must be perpendicular to the first. For λ > 1/2, the squared axis dot product must "
                        + "equal 1 − 1/(2λ), and the joint maximum squared chord is 4. "
                        + "In either branch with positive λ, the probe must be perpendicular to the relative vector w "
                        + "of the chosen axis pair. These conditions are also sufficient."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("two-pulse-unit-pure-imaginary-norm"),
                DeclarationHandle.Create(Prefix + "normSq_im"),
                H("Imaginary norm of a pure unit quaternion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A pure unit quaternion has zero scalar part, "
                    + "so its imaginary part has squared norm one. This supplies the unit-axis "
                    + "hypothesis for the pulse lift."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("two-pulse-unit-relative-lift"),
                DeclarationHandle.Create(Prefix + "relative_unit"),
                H("Unit relative lift"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any real pulse areas and axes with unit imaginary parts, "
                    + "the relative lift C = P̄Q has squared norm one. "
                    + "Conjugation preserves the squared norm, and the squared norm is multiplicative."))),
                DescribeRole.Theorem))));

    private static Formula ChordFormula()
    {
        var w = F.Id("w");
        var x = F.Id("x");
        var t = F.Id("t");
        var normW = Square(Seq(Vert, Sp, w, Sp, Vert));
        var dot = Square(Parens(Seq(w, Sp, Cdot, Sp, x)));
        return Disp(Seq(Square(F.Id("d")), Parens(x), Sp, Eq, Sp, D(4),
            Parens(Seq(normW, Sp, Minus, Sp, dot)), Sp, Leq, Sp,
            D(1, 6), t, Parens(Seq(D(1), Sp, Minus, Sp, t))));
    }

    private static Formula FixedAreaFormula()
    {
        var m = F.Id("m");
        return Disp(Seq(Operatorname, Grp(F.Id("max")), Underscore, Grp(F.Id("v"), Comma, F.Id("x")),
            Sp, Square(F.Id("d")), Parens(Seq(F.Id("v"), Comma, F.Id("x"))), Sp, Eq, Sp,
            D(1, 6), m, Parens(Seq(D(1), Sp, Minus, Sp, m)), Comma, Sp, m, Sp, Eq, Sp,
            Operatorname, Grp(F.Id("min")), Parens(Seq(LambdaLower, Comma, Frac, Grp(D(1)), Grp(D(2))))));
    }
}
