using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class BilateralRouteMomentsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How does the native bilateral gate average a displacement between two routes?",
        H("The addressed quaternion second moments"),
        Blocks(
            Paragraph(Text("A native address denotes a quaternion with real part one half and independent signs on the three imaginary halves. Select a left and a right address uniformly. Each acts on the same four-coordinate displacement, by left multiplication and conjugated right multiplication respectively.")),
            Describe.Lean(DescribeId.Create("unit-norm-sq"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/BilateralRouteMoments.unit_normSq"),
                H("Every native address gives a quaternion of squared norm one"),
                StatementSource.FromAuthor(Equal(Call("normSq", Call("unit", F.Id("r"))), Num(1))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Each of the four coordinates contributes one quarter to the squared norm. Flipping an address sign changes the corresponding imaginary coordinate. Replacing the quaternion by zero makes its squared norm zero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bilateral-route-moments"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/BilateralRouteMoments.bilateral_route_moments"),
                H("The uncentered second moment is isotropic at every right address"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("momentLaw"), Open, F.Id("e"), Comma, Sp, F.Id("momentRead"), Open, F.Id("e"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Let d denote the displacement and R the chosen right unit. At fixed R the eight left addresses have mean one half of d times the quaternion conjugate of R. Each diagonal entry of their uncentered second moment is one quarter of the squared norm of d, and all off-diagonal entries vanish. Averaging over the eight right addresses preserves that tensor and gives mean d/4. Centering the complete gate law subtracts the outer product of d with itself divided by sixteen.")),
                    Paragraph(Text("An independent fair choice of displacement sign makes the mean zero and keeps the uncentered second moment. For the two equal-time endpoints with integer pairs (745,144) and (756,65), the normalization is the square root of 575761. The squared norms of their half-sum and half-difference are 361/362 and 1/362. The half-difference therefore contributes 1/1448 on each of the four diagonal entries."))),
                DescribeRole.Theorem))));
}
