using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class HurwitzNativeFidelityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A native address A is one of the eight Hurwitz units (1±i±j±k)/2. Each ordered pair (A,B) gives a fidelity F(v)=Re(Av B̄)² on an imaginary unit pointer v. Every reading uses the same three-dimensional mounting for the two pointers. The sixty-four addresses include zero, three coordinate intensities, and four unoriented cube-diagonal intensities with coefficient entries ±1/2.",
        H("Surviving a common unknown rotation"),
        Blocks(
            Describe.Lean(DescribeId.Create("sharp-form-comparison"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/HurwitzNativeFidelity.sharp_frobenius_constant"),
                H("The sharp comparison for every real symmetric matrix"),
                StatementSource.FromAuthor(Disp(Seq(D(1,0), Sp, Le, Sp, F.Id("K")))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For a real symmetric 3×3 matrix H, let E be the sum of the squares of its nine entries. A real K satisfies E≤K m² for every H and every m bounding the absolute values of all its native quadratic readings exactly when K≥10.")),
                    Paragraph(Text("Let d be the three coordinate readings and r the four cube-direction readings. Both groups sum to the trace. For m>0, dividing the seven numbers (d,−r) by m gives a zero-sum vector with entries in [−1,1]. Round its entries to ±1, rounding zero up. Seven signs have an odd sum, so the total distance moved is at least one. The seven absolute values therefore sum to at most six, and their squares sum to at most six. In the original units the energy is the sum of the seven squares plus the four cube squares, less half the squared trace. This gives E≤10m². When m=0 every reading vanishes and the same identity gives E=0.")),
                    Paragraph(Text("The integer matrix with diagonal (1,−1,0) and only H₁₂=H₂₁=2 off the diagonal gives E=10. Its maximum native reading in absolute value is one and its eigenvalues are √5, −√5, and zero. The repeated-address reading is zero, while an axial address reads one."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sharp-common-mounting"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/HurwitzNativeFidelity.sharp_common_mount"),
                H("Exact separation for two unit pointers"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("m"), Eq, Frac,
                    Grp(Sqrt, Grp(D(1), Minus, F.Id("p"), Caret, Grp(D(2)))),
                    Grp(Sqrt, Grp(D(5)))))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Fix unit u and v, let p=u·v, and apply a common proper rotation Q to both. For each mounting measure the largest absolute difference across its sixty-four fidelity readings. Its minimum over Q is attained and equals the displayed m. Parallel and antiparallel pointers have m=0.")),
                    Paragraph(Text("The difference of the two projectors has squared Frobenius norm 2(1−p²). The first theorem gives the lower bound. For attainment when u≠±v, normalize u+v and u−v to an orthogonal pair. Map them to an explicit orthonormal pair in the coordinate plane whose symmetric cross term is the integer extremizing matrix divided by √5. Extending both pairs by their cross products gives an orientation-preserving change of frame. In that mounting the projector difference is m times the extremizing matrix. For coordinate pointers a quarter turn can reverse the signed axial difference from +1 to −1.")),
                    Paragraph(Text("An unknown common rotation preserves the inner product of the pointers. The derivation with exact rational transport examples is recorded at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7314295524."))),
                DescribeRole.Theorem))));
}
