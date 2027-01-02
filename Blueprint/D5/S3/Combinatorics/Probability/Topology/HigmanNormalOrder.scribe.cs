using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability.Topology;
internal sealed class HigmanNormalOrderDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Probability/Topology/HigmanNormalOrder.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "HigmanNormalOrder", H("Complex unitary Higman curvature obstruction"), Blocks(
            Paragraph(Text("This actual complex matrix theorem removes the finite-order premise of the literal FlagHigman obstruction for unitary edge gains. We use finite spectral orbits over an algebraic closure and polynomial spectral mapping with Cayley–Hamilton, descend nilpotence through the injective entrywise algebra map, and eliminate normal nilpotents via the C-star norm. Scalar normalization of the projective relation then suffices, without any matrix diagonalization hypothesis or continuous functional calculus premise. The original four relation contractions and recorded integer commutator contraction remain explicit witness data; this module does not construct the full aspherical simplicial carriers or claim a general complex invertible nonnormal obstruction. The classical Higman finite-order descent is credited in FlagHigman; no historical priority or matricial approximation claim.")),
            Describe.Lean(DescribeId.Create("normal-squaring-finite-order"), DeclarationHandle.Create(Prefix + "normal_squaring_finite_order"),
                H("normal squaring finite order"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An invertible normal complex matrix conjugate to its square has finite order. Finite spectral orbits over an algebraic closure give a common exponent, polynomial spectral mapping and Cayley–Hamilton give nilpotence, and the C-star norm kills normal nilpotence."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normal-projective-squaring-finite-order"), DeclarationHandle.Create(Prefix + "normal_projective_squaring_finite_order"),
                H("normal projective squaring finite order"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A normal matrix lift of a projective element conjugate to its square has finite projective order. The scalar discrepancy is absorbed by multiplying the lift by that scalar, preserving normality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normal-higman-finite-order"), DeclarationHandle.Create(Prefix + "normal_higman_finite_order"),
                H("normal higman finite order"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each of the four actual Higman flag-loop witnesses, normal raw lifts imply finite order of its projective gain using the literal relation contraction and the preceding normal matrix theorem."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raw-path-unitary"), DeclarationHandle.Create(Prefix + "raw_path_unitary"),
                H("raw path unitary"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Actual unitary matrix edges have unitary product along every literal signed flag path; both reversed arrows and concatenation preserve membership."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("complex-unitary-higman-torus-obstruction"), DeclarationHandle.Create(Prefix + "complex_unitary_higman_torus_obstruction"),
                H("complex unitary higman torus obstruction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive physical matrix width over the complex field, actual unitary curved gains with the two literal marked Higman relation witnesses cannot realize a nontrivial phase on their recorded commutator contraction. No finite-order or finite-field hypothesis remains."))), DescribeRole.Theorem)
        )));
}
