using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class OptimalTwoPhaseGainDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which two common phases best reveal departures from a circular three-node design?",
        H("A sharp bound for the change of a measured mean projector"),
        Blocks(
            Paragraph(Text("Three points zⱼ on the complex unit circle have real weights wⱼ of sum one. Signed weights form a normalized linear combination of the three projectors. Ordinary exposures use nonnegative weights. Their first two moments are μ₁=Σwⱼzⱼ and μ₂=Σwⱼzⱼ². Measure the mean rank-one real projector along the unit vectors (k,Re zⱼ,Im zⱼ)/√(1+k²), repeat after a common rotation θ, and call the squared Frobenius distance between the two matrices D. A squared Frobenius distance counts both copies of each off-diagonal entry. Set x=k², c=cos θ and E=4|μ₁|²+2|μ₂|².")),
            Describe.Lean(DescribeId.Create("optimal-two-phase-gain"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/OptimalTwoPhaseGain.optimal_two_phase_gain"),
                H("The minimum observable fraction of the two-harmonic defect"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("optimalLaw"),Open,F.Id("k"),Comma,F.Id("g"),Comma,F.Id("reading"),Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("A number b satisfies bE≤D for every positive three-node design with distinct locations if and only if b≤(1−c)min(x,1+c)/(1+x)². The largest universally retained fraction is 1/3. It occurs exactly at x=1/2 and c=−1/2, for example at k=1/√2 and θ=2π/3. At those settings every normalized nonnegative three-node design satisfies 3D=E. Its two measured matrices agree exactly when all three weights equal one third and, for every pair of different indices i and j, the planar unit vectors zᵢ and zⱼ have dot product −1/2.")),
                    Paragraph(Text("The axial–tangent matrix entries transform in the first harmonic. The traceless tangent block transforms in the second. Their squared contributions to D have respective numerators 4x(1−c)|μ₁|² and 2(1−c²)|μ₂|² with common denominator (1+x)². The two possible limiting fractions are both attained by distinct positive designs. For the first mode use the nodes 1 and 3/5±4i/5 with weights 7/32,25/64,25/64. For the second use 1 and −3/5±4i/5 with weights 3/8,5/16,5/16.")),
                    Paragraph(Text("The identity for E splits it into the sum of (3wⱼ−1)² and twice the sum of wᵢwⱼ(1+2 Re(conj(zᵢ)zⱼ))² over the three index pairs i<j. This gives the zero classification even when an input weight vanishes or node locations coincide. For example, if z₀=z₁=z₂=1 and all three weights are one third, each indexed pair has dot product one. Then μ₁=μ₂=1, E=6 and the optimal settings give D=2. The least-visible fraction compares the full mean matrices at two observation phases. An experiment with only one chosen quadratic form need not retain it."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("signed-optimal-two-phase-gain"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/OptimalTwoPhaseGain.signed_optimal_two_phase_gain"),
                H("The sharp gain for real weights of total mass one"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("signedGainLaw"),Open,F.Id("k"),Comma,F.Id("g"),Comma,F.Id("reading"),Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Allow negative weights and coincident nodes while keeping the total mass equal to one. The largest b for which bE≤D throughout this class is still (1−c)min(x,1+c)/(1+x)². At x=1/2 and c=−1/2 every signed triple satisfies 3D=E. Both estimates follow from the two nonnegative squared harmonic amplitudes in D. The positive distinct triples already attain the gain bound, and their inclusion in the signed class proves its sharpness."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("latitude-projector-entries"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/OptimalTwoPhaseGain.coords"),
                H("The six entries of a mean projector from the first two circular moments"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("P"),Sp,Eq,Sp,F.Id("H")))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Let μ₁ and μ₂ be the first two moments of three circular nodes with real weights of total mass one. At common unit phase g, put U+iV=gμ₁, X+iY=g²μ₂ and d=1+k². The mean projector P has its six upper-triangular entries in axial-first order. They equal H=(k²/d,kU/d,kV/d,(1+X)/(2d),Y/(2d),(1−X)/(2d)). Applying any prescribed real symmetric quadratic to P gives its mean reading on the normalized rays."))),
                DescribeRole.Theorem))));
}
