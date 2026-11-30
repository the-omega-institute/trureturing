using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class PlanarPadeDeficitDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/PlanarPadeDeficit";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact rational comparison of planar Cayley lifts and the first two diagonal Padé steps.",
        H("Planar Padé projective deficit"),
        Blocks(
            Describe.Lean(DescribeId.Create("planar-phi-projective-deficit"),
                DeclarationHandle.Create($"{Module}.planar_phi_projective_deficit"),
                H("Relative planar lift determines the projective deficit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For nonzero planar seeds (a,b) and (c,d), set s=ac+bd and t=ad−bc. "
                        + "The relative quaternion of their homogeneous Cayley lifts is the lift of (s,t). "
                        + "The deficit 1−κ_proj, where κ_proj is the squared normalized dot product, is (2st)²/(s²+t²)².")),
                    Paragraph(Text("The identity follows from Hamilton multiplication of the two planar lifts. "
                        + "Norm multiplicativity and the Gram determinant identity give the positive denominator "
                        + "and the squared imaginary numerator. Exact finite ratio addition then gives the deficit."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pade-one-two-projective-deficit"),
                DeclarationHandle.Create($"{Module}.pade_one_two_projective_deficit"),
                H("The first two diagonal Padé steps have an exact rational deficit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At rational input m/n, n positive, the first two seeds are "
                    + "(2n,m) and (12n²−m²,6mn). Their relative seed has s=4n(6n²+m²) and t=m³. "
                    + "Both seeds are nonzero and the general deficit formula applies to their homogeneous lifts."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pade-one-two-deficit-zero-criterion"),
                DeclarationHandle.Create($"{Module}.pade_one_two_deficit_zero_iff"),
                H("The deficit vanishes exactly at zero input"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The scalar coordinate s of the relative seed is nonzero because n is positive. "
                    + "The ratio denominator is therefore positive. Cross multiplication and integer cancellation "
                    + "show that the squared numerator vanishes precisely when m³ vanishes, which is equivalent to m=0."))),
                DescribeRole.Theorem)),
        []));
}
