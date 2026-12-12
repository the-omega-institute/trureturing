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
                        "With c = cos(β/2), s = sin(β/2), and d = |det(p,q)|, the squares "
                        + "of half the dominant CHSH harmonic amplitudes are U = c²‖p‖² + s²‖q‖² + |sin β|d and "
                        + "V = c²‖q‖² + s²‖p‖² + |sin β|d. The shift θ + β/2 writes each score "
                        + "as a single harmonic. In each row pair the smaller squared half-amplitude "
                        + "is at most the mean c²‖p‖² + s²‖q‖², with p and q interchanged for the second pair. "
                        + "Both means are at most one.")),
                    Paragraph(Text(
                        "Write E for the strict violation set and A and B for the open balls "
                        + "with half-widths H(U) and H(V), respectively. The center of A is [arg(v) − β/2], "
                        + "where v is the larger-norm midpoint coefficient cp ± sJq and J(x,y) = (−y,x). "
                        + "Lean chooses the minus sign when sin β · det(p,q) ≥ 0 and the plus sign otherwise. "
                        + "The center of B uses the same rule with p and q interchanged. Brackets denote "
                        + "classes modulo π. The half-width is "
                        + "arccos(1/√z) for z > 1 and zero for z ≤ 1. Each arc is nonempty exactly "
                        + "when its squared half-amplitude exceeds one. An angle belongs to the "
                        + "union exactly when M(θ) > 2 for any real representative θ. For the two "
                        + "candidate scores, both their sum and their difference lie in [−4, 4] "
                        + "because each reduces to twice a signed sum of two correlators. This "
                        + "excludes simultaneous strict violations, using the sign argument of "
                        + "Liang et al., Appendix B, Eqs. (19)–(23) of arXiv:0909.0990v3. "
                        + "Open-ball lengths add, and the Haar mass is π.")),
                    Paragraph(Text(
                        "Hall and Cheng's Theorem 1 in §3.2 of arXiv:2109.09890v3 assumes unbiased "
                        + "observables. It gives an attained bound for fixed strengths and relative angles, "
                        + "with the optimizing frames given in Appendix A, Eq. (65). "
                        + "The rotation law fixes Alice's frame relative to the tensor and measures Bob's rotation."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("anisotropic-chsh-orthogonal-openings"),
                DeclarationHandle.Create(Module + "orthogonal_openings"),
                H("Orientation-independent amplitudes for orthogonal pairs"),
                StatementSource.FromAuthor(OrthogonalStatement()),
                AssessedProvenance.FromRepo(WallmanLiangBartlett),
                Blocks(Paragraph(Text(
                    "Take any real planar tensor T and any real γ with both openings π/2. The two "
                    + "transformed directions are the rows of T after a determinant-one orthogonal "
                    + "row rotation. Their summed squared norm is F, the squared Frobenius norm of T, "
                    + "and their absolute determinant is D = |det T|. The displayed implication "
                    + "takes the sum-of-squares and product identities for the two real inputs as premises. "
                    + "The singular values of a real planar tensor satisfy those identities by taking "
                    + "the trace and determinant of TᵀT. For T = vI the common squared half-amplitude "
                    + "is 2v², including the unit-strength Bell-state case of Wallman, Liang and Bartlett, "
                    + "§II.A.2, Eqs. (12)–(14) of arXiv:1012.1737v2, up to the azimuth convention."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("anisotropic-chsh-diagonal-pi-div-three"),
                DeclarationHandle.Create(Module + "diagonal_pi_div_three"),
                H("The diagonal tensor law at openings π/3"),
                StatementSource.FromAuthor(DiagonalStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For T = diag(1, 1/2) in (Z, X) order, p = (cos γ, (sin γ)/2) and "
                        + "q = (cos(γ + π/3), sin(γ + π/3)/2). "
                        + "With both openings π/3, the amplitude and strict arc formulas hold for every real γ. "
                        + "Here L denotes squared Euclidean length, and E, A, B, H and M have the meanings above.")),
                    Paragraph(Text(
                        "Use the two-qubit correlation tensor of Quantum Geometry §13.2 for the normalized "
                        + "state cos(π/12)|00⟩ + sin(π/12)|11⟩. The operator Z⊗Z fixes both basis components, "
                        + "so its expectation is one. The operator X⊗X swaps them, giving expectation "
                        + "2 cos(π/12) sin(π/12) = sin(π/6) = 1/2. The mixed operators Z⊗X and X⊗Z "
                        + "map both components into the orthogonal span of |01⟩ and |10⟩, so their expectations "
                        + "vanish. This calculation identifies the planar block in (Z, X) order. "
                        + "The kernel-checked theorem starts from that explicit tensor.")),
                    Paragraph(Text(
                        "The following rational pairs are checked Lean applications of the all-γ law. "
                        + "At γ = −π/6 the Alice bisector points along Z and the pair (U,V) "
                        + "is (19/16, 19/16). Both disjoint strict arcs are nonempty. At γ = 0 "
                        + "the pair is (79/64, 61/64) and only the U arc is nonempty. At γ = π/3 "
                        + "the bisector points along X and the pair is (13/16, 13/16), so both arcs "
                        + "are empty. "
                        + "The respective probabilities are 4H(19/16)/π, 2H(79/64)/π, and zero."))),
                DescribeRole.Theorem))));

    private static Formula RotationStatement() =>
        Disp(new Formula.Aligned([.. ArcClauses()]));

    private static Formula[] ArcClauses()
    {
        Formula eventSet = F.Id("E");
        Formula arcA = F.Id("A");
        Formula arcB = F.Id("B");
        Formula u = F.Id("U");
        Formula v = F.Id("V");
        return [
            Seq(eventSet, Eq, arcA, Sp, Cup, Sp, arcB, Comma, Sp, Quad, Sp,
                Call("Disjoint", arcA, arcB)),
            Seq(NonemptyAboveOne(arcA, u), Comma, Sp, Quad, Sp, NonemptyAboveOne(arcB, v)),
            Seq(Forall, Sp, Theta, Comma, Sp, OpenBracket, Theta, CloseBracket, Sp, InMacro, Sp, eventSet,
                Sp, Iff, Sp, Call("M", Theta), Gt, D(2)),
            Seq(Fraction(Call("vol", eventSet), Pi), Eq, Fraction(D(2), Pi),
                Open, Call("H", u), Plus, Call("H", v), Close)
        ];
    }

    private static Formula OrthogonalStatement()
    {
        Formula u = F.Id("U");
        Formula v = F.Id("V");
        Formula f = F.Id("F");
        Formula d = F.Id("D");
        Formula first = new Formula.Subscript(F.Id("s"), D(1));
        Formula second = new Formula.Subscript(F.Id("s"), D(2));
        return Disp(new Formula.Aligned([
            Seq(Alpha, Eq, Beta, Eq, Fraction(Pi, D(2)), Comma, Sp, Quad, Sp,
                u, Eq, v, Eq, Fraction(f, D(2)), Plus, d),
            Seq(Forall, Sp, first, Comma, second, Sp, InMacro, Sp, Mathbb, Grp(F.Id("R")), Comma, Sp,
                f, Eq, Square(first), Plus, Square(second), Sp, Land, Sp, d, Eq, first, second,
                Sp, Rightarrow, Sp, u, Eq, v, Eq,
                Fraction(Square(Seq(Open, first, Plus, second, Close)), D(2)))
        ]));
    }

    private static Formula DiagonalStatement()
    {
        Formula p = F.Id("p");
        Formula q = F.Id("q");
        return Disp(new Formula.Aligned([
            Seq(F.Id("T"), Eq, Call("diag", D(1), Fraction(D(1), D(2))), Comma, Sp, Quad, Sp,
                Alpha, Eq, Beta, Eq, Fraction(Pi, D(3))),
            Seq(F.Id("U"), Eq, DiagonalAmplitude(p, q), Comma, Sp, Quad, Sp,
                F.Id("V"), Eq, DiagonalAmplitude(q, p)),
            .. ArcClauses()
        ]));
    }

    private static Formula DiagonalAmplitude(Formula first, Formula second) =>
        Seq(Fraction(D(3), D(4)), Call("L", first), Plus,
            Fraction(D(1), D(4)), Call("L", second), Plus, Fraction(D(3), D(8)));

    private static Formula NonemptyAboveOne(Formula arc, Formula amplitude) =>
        Seq(arc, Sp, Neq, Sp, Emptyset, Sp, Iff, Sp, D(1), Lt, amplitude);

    private static Formula Square(Formula value) => new Formula.Power(value, D(2));

    private static Formula Fraction(Formula numerator, Formula denominator) =>
        new Formula.Fraction(numerator, denominator);
}
