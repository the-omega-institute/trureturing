using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds;

internal sealed class AnisotropicCHSHRotationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuantumBounds/AnisotropicCHSHRotation.";
    private static readonly LibraryNoteRef LiangHarriganBartlettRudolph =
        LibraryNoteRef.Create("D5/L/BellInequalities/liangharriganbartlettrudolph2010random");
    private static readonly LibraryNoteRef HallCheng =
        LibraryNoteRef.Create("D5/L/BellInequalities/hallcheng2022horodecki");
    private static readonly LibraryNoteRef WallmanLiangBartlett =
        LibraryNoteRef.Create("D5/L/BellInequalities/wallmanliangbartlett2011nonclassical");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact probability of strict planar CHSH violation when Bob rotates uniformly with Alice fixed.",
        H("Anisotropic planar CHSH rotation"),
        Blocks(
            Paragraph(Text(
                "Write e(t) = (cos t, sin t). In the tensor model, Alice's settings at γ and γ + α "
                + "give p = Tᵀe(γ) and q = Tᵀe(γ + α). The law uses the pointwise bounds "
                + "‖p‖² ≤ 1 and ‖q‖² ≤ 1. Bob samples θ uniformly modulo π and uses angles θ and θ + β. "
                + "The four real correlations are the dot products of p and q with Bob's two unit vectors. "
                + "The score M(θ) is the greatest absolute single-minus sum of those entries.")),
            Describe.Lean(
                DescribeId.Create("anisotropic-chsh-rotation-law"),
                DeclarationHandle.Create(Module + "rotation_law"),
                H("Disjoint strict arcs and their probability"),
                StatementSource.FromAuthor(RotationStatement()),
                AssessedProvenance.FromRepo(LiangHarriganBartlettRudolph, HallCheng, WallmanLiangBartlett),
                Blocks(
                    Paragraph(Text(
                        "With c = cos(β/2), s = sin(β/2), and d = |det(p,q)|, the two squared "
                        + "quarter-amplitudes are U = c²‖p‖² + s²‖q‖² + |sin β|d and "
                        + "V = c²‖q‖² + s²‖p‖² + |sin β|d. The shift θ + β/2 writes each score "
                        + "as a single harmonic. The two choices of sign within each row pair have "
                        + "opposite determinant terms. The smaller squared amplitude in each pair "
                        + "is at most the mean of the two, which is at most one.")),
                    Paragraph(Text(
                        "Write E for the strict violation set and A and B for the open balls "
                        + "with half-widths H(U) and H(V), respectively. The half-width is "
                        + "arccos(1/√z) for z > 1 and zero for z ≤ 1. Each arc is nonempty exactly "
                        + "when its squared quarter-amplitude exceeds one. An angle belongs to the "
                        + "union exactly when M(θ) > 2 for any real representative θ. For the two "
                        + "candidate scores, both their sum and their difference lie in [−4, 4] "
                        + "because each reduces to twice a signed sum of two correlators. This "
                        + "excludes simultaneous strict violations, using the sign argument of "
                        + "Liang et al., Appendix B. Open-ball lengths add, and the Haar mass is π.")),
                    Paragraph(Text(
                        "Hall and Cheng's Theorem 1 optimizes the frames at fixed openings. Here "
                        + "Alice's directions relative to the tensor are held fixed. For an isotropic "
                        + "tensor T = vI and orthogonal openings the two squared amplitudes are 2v², "
                        + "which gives the isotropic orthogonal law used by Wallman, Liang and Bartlett."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("anisotropic-chsh-three-orientations"),
                DeclarationHandle.Create(Module + "example_orientations"),
                H("Two, one, and zero arcs for the same tensor"),
                StatementSource.FromAuthor(ExampleStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take T = diag(1, 1/2) in (Z, X) order and set both openings to π/3. "
                    + "At γ = −π/6 the Alice bisector points along Z and the pair (U,V) "
                    + "is (19/16, 19/16). Both disjoint strict arcs are nonempty. At γ = 0 "
                    + "the pair is (79/64, 61/64) and only the U arc is nonempty. At γ = π/3 "
                    + "the bisector points along X and the pair is (13/16, 13/16), so both arcs "
                    + "are empty. In each case E is the disjoint union of A and B, and their "
                    + "nonemptiness and normalized measure follow the displayed rotation law. "
                    + "The respective probabilities are 4H(19/16)/π, 2H(79/64)/π, and zero."))),
                DescribeRole.Theorem))));

    private static Formula RotationStatement()
    {
        Formula eventSet = F.Id("E");
        Formula arcA = F.Id("A");
        Formula arcB = F.Id("B");
        Formula u = F.Id("U");
        Formula v = F.Id("V");
        return Disp(new Formula.Aligned([
            Seq(eventSet, Eq, arcA, Sp, Cup, Sp, arcB, Comma, Sp, Quad, Sp,
                Call("Disjoint", arcA, arcB)),
            Seq(NonemptyAboveOne(arcA, u), Comma, Sp, Quad, Sp, NonemptyAboveOne(arcB, v)),
            Seq(Forall, Sp, Theta, Comma, Sp, OpenBracket, Theta, CloseBracket, Sp, InMacro, Sp, eventSet,
                Sp, Iff, Sp, Call("M", Theta), Gt, D(2)),
            Seq(Fraction(Call("vol", eventSet), Pi), Eq, Fraction(D(2), Pi),
                Open, Call("H", u), Plus, Call("H", v), Close)
        ]));
    }

    private static Formula ExampleStatement() =>
        Disp(new Formula.Aligned([
            Seq(F.Id("T"), Eq, Call("diag", D(1), Fraction(D(1), D(2))), Comma, Sp,
                Alpha, Eq, Beta, Eq, Fraction(Pi, D(3))),
            ExampleAmplitudes(Seq(Minus, Fraction(Pi, D(6))), Fraction(D(1, 9), D(1, 6)), Fraction(D(1, 9), D(1, 6))),
            ExampleAmplitudes(D(0), Fraction(D(7, 9), D(6, 4)), Fraction(D(6, 1), D(6, 4))),
            ExampleAmplitudes(Fraction(Pi, D(3)), Fraction(D(1, 3), D(1, 6)), Fraction(D(1, 3), D(1, 6)))
        ]));

    private static Formula NonemptyAboveOne(Formula arc, Formula amplitude) =>
        Seq(arc, Sp, Neq, Sp, Emptyset, Sp, Iff, Sp, D(1), Lt, amplitude);

    private static Formula ExampleAmplitudes(Formula angle, Formula u, Formula v) =>
        Seq(GammaLower, Eq, angle, Sp, Rightarrow, Sp, Open, F.Id("U"), Comma, Sp, F.Id("V"), Close,
            Eq, Open, u, Comma, Sp, v, Close);

    private static Formula Fraction(Formula numerator, Formula denominator) =>
        new Formula.Fraction(numerator, denominator);
}
