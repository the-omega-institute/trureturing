using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Nijenhuis;

internal sealed class ReverseAttachmentDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Nijenhuis/ReverseAttachment";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The companion chart, signed lift and uniqueness of the original germs in physical time.",
        H("Reverse attachment at a simple zero-eigenvalue wall"),
        Blocks(
            Node("phi", "Φ", "Projection to companion phase space", DescribeRole.Definition,
                StatementSource.WithoutFormula(),
                "The defining equation is Φ = companionPhase ∘ foldPhase. The map takes a lifted phase ((x,u),(p,P)) to the original phase. First set y = −u² and r = P/(−2u). Then set (w,z) = (−x−y,xy) and (πw,πz) = ((yr−xp)/(x−y),(r−p)/(x−y)). The defining map is total in Lean, with the real field's total division."),
            Node("ordered-roots", "orderedRoots", "Ordered root and covector coordinates", DescribeRole.Definition,
                StatementSource.WithoutFormula(),
                "For every original phase s = ((w,z),(πw,πz)), put d = √(w²−4z), x = (−w+d)/2 and y = (−w−d)/2. The map returns ((x,y),(−πw+yπz,−πw+xπz)). It is defined on the whole phase space."),
            Node("lifted-field", "liftedField", "Canonical lifted vector field", DescribeRole.Definition,
                StatementSource.FromAuthor(Disp(Seq(F.Id("liftedField"), Sp, F.Id("c"), Sp, F.Id("E"), Sp, Eq, Sp,
                    F.Id("hamiltonianField"), Sp, Parenthesized(Seq(F.Id("liftedHamiltonian"), Sp, F.Id("c"), Sp, F.Id("E")))))),
                "For every real polynomial c and real level E, this is a map from lifted phase space to itself."),
            Node("roots-chart", "roots_chart", "Recovery of the original phase from the ordered chart", DescribeRole.Theorem,
                StatementSource.WithoutFormula(),
                "For every phase s = ((w,z),(πw,πz)) with w²−4z > 0, write ((x,y),(p,r)) = orderedRoots(s). Then y < x, −x−y = w, xy = z, and companionPhase(orderedRoots(s)) = s as a full cotangent phase."),
            Node("roots-companion", "roots_companion", "Recovery of the separated phase", DescribeRole.Theorem,
                StatementSource.FromAuthor(Disp(Seq(F.Id("y"), Sp, Lt, Sp, F.Id("x"), Sp, Longrightarrow, Sp,
                    F.Id("orderedRoots"), Parenthesized(Seq(F.Id("companionPhase"), Parenthesized(F.Id("s")))), Sp, Eq, Sp, F.Id("s")))),
                "For every separated phase s = ((x,y),(p,r)) with y < x this equality holds, including both covector coordinates."),
            Node("lifted-field-smooth", "liftedField_smooth", "Continuous differentiability of the lifted field", DescribeRole.Theorem,
                StatementSource.WithoutFormula(),
                "For every real polynomial c, real E and lifted phase s = ((x,u),(p,P)) with x > 0, the full field liftedField(c,E) is C¹ at s."),
            Node("original-side", "OriginalSide", "Original one-sided Hamiltonian germ", DescribeRole.Definition,
                StatementSource.WithoutFormula(),
                "For c a real polynomial, E,J,a,p,σ real and η a real-time phase curve, write η(q) = ((w(q),z(q)),(πw(q),πz(q))). OriginalSide(c,E,J,a,p,σ,η) means that eventually as q → 0 from above, z(q) ≠ 0, η has derivative σ times the original Hamiltonian field at η(q), and H(η(q)) = E and F(η(q)) = J. In the same right-hand filter, ((w(q),z(q)),πw(q)) tends to ((−a,0),−p)."),
            Node("original-side-unique", "originalSide_unique", "Uniqueness in original physical time", DescribeRole.Theorem,
                StatementSource.WithoutFormula(),
                "For every c,E,J,a,p,σ and phase curves η₁,η₂, assume a > 0, c(0) > 0, σ² = 1 and OriginalSide(c,E,J,a,p,σ,ηᵢ) for i = 1,2. Then η₁(q) = η₂(q) eventually as q → 0 from above. The regular equation in the signed-root coordinate includes the outward time as a dependent variable."),
            Node("outward-tendsto", "outward_tendsto", "The outward parameter and punctured physical time", DescribeRole.Theorem,
                StatementSource.WithoutFormula(),
                "For every real σ ≠ 0, the map q ↦ σq sends the right-hand neighborhood filter of 0 to the punctured neighborhood filter of 0 in the sense of Tendsto."),
            Node("physical-lift", "PhysicalLift", "Signed lifted solution and inverse physical clock", DescribeRole.Definition,
                StatementSource.WithoutFormula(),
                "For real polynomial c, real E,J,a,p,P,b, lifted phase curve γ and real map S, write γ(τ) = ((x(τ),u(τ)),(p(τ),P(τ))). Let T(τ) = ∫₀^τ u(v)² dv, L = (−b,b), B = (T(−b),T(b)) and η = Φ ∘ γ ∘ S.",
                "The wall fields require γ(0) = ((a,0),(p,P)), u′(0) = −P/(4a), −P/(4a) ≠ 0, b > 0 and T(−b) < 0 < T(b). The clock is strictly increasing on [−b,b]. At every τ ∈ L, T′(τ) = u(τ)², γ′(τ) = liftedField(c,E)(γ(τ)), x(τ) > 0, the lifted Hamiltonian is zero, and the lifted integral at (x(τ),p(τ)) is J.",
                "The inverse satisfies S(0) = 0, is continuous on B and maps B into L. For every t ∈ B, T(S(t)) = t, and for every τ ∈ L, S(T(τ)) = τ. For every nonzero t ∈ B the phase η has derivative equal to the original Hamiltonian field at η(t) and satisfies H(η(t)) = E and F(η(t)) = J.",
                "As t → 0 in the punctured two-sided filter, the original base and tangential momentum tend jointly to ((−a,0),−p), and u(S(t))πz(η(t)) tends to −P/(2a)."),
            Node("reverse-attachment", "reverse_attachment", "Both original germs through one signed lift", DescribeRole.Theorem,
                StatementSource.WithoutFormula(),
                "For every c,E,J,a,p,P with a > 0, c(0) > 0, P² = 8c(0) and p²/2+c(a)/a = aE−J, there exist γ,b,S satisfying PhysicalLift(c,E,J,a,p,P,γ,b,S). Use the associated u,T,L,B of that predicate.",
                "Eventually as nonzero t tends to zero, t ∈ B, S(t) ∈ L, S(t) > 0 iff t > 0, S(t) < 0 iff t < 0, u(S(t)) ≠ 0, and S′(t) = 1/u(S(t))².",
                "For every real σ with σ² = 1, the curve η(q) = Φ(γ(S(σq))) satisfies OriginalSide(c,E,J,a,p,σ,η). For every phase curve ζ satisfying OriginalSide with those same parameters, ζ(q) = η(q) eventually as q → 0 from above."),
            Node("original-side-wall-energy", "originalSide_wall_energy", "Necessity of the wall energy equation", DescribeRole.Theorem,
                StatementSource.FromAuthor(Disp(Seq(new Formula.Fraction(Seq(F.Id("p"), Caret, Grp(D(2))), D(2)),
                    Sp, Plus, Sp, new Formula.Fraction(Seq(F.Id("c"), Parenthesized(F.Id("a"))), F.Id("a")),
                    Sp, Eq, Sp, F.Id("a"), Sp, F.Id("E"), Sp, Minus, Sp, F.Id("J")))),
                "For every c,E,J,a,p,σ and phase curve η, the displayed equality holds under a > 0, c(0) > 0 and OriginalSide(c,E,J,a,p,σ,η). This implication allows p = 0 and does not impose σ² = 1."))));

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);

    private static DocumentBlock Node(string id, string name, string heading, DescribeRole role,
        StatementSource statement, params string[] description) =>
        Describe.Lean(DescribeId.Create("reverse-attachment-" + id), DeclarationHandle.Create(Module + "." + name),
            H(heading), statement, AssessedProvenance.FromRepo(),
            Blocks([.. description.Select(line => Paragraph(DefinitionDsl.Text(line)))]), role);
}
