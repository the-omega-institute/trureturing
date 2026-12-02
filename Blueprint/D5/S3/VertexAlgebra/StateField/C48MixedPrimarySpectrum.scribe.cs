using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48MixedPrimarySpectrumDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reconstructing the c=48 primary bracket",
        H("Reconstructing the c=48 primary bracket"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("c48-jacobi-four-form-bracket-sign"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/StateField/C48MixedPrimarySpectrum.bracket_eq_or_eq_neg_of_jacobiOperator_eq"),
                H("The primary product is determined up to sign"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("On the same finite-dimensional weight-three primary space P with a nondegenerate symmetric complex bilinear form, let two alternating brackets have the Ward contractions and cyclic pairings in the Lean statement. Assume dim P is at least three and the first bracket action satisfies the mixed commutator identity. If the two Jacobi operators agree, then the two brackets differ by at most an overall sign. The normalized Jacobi four-form operator is the negative of the Jacobi operator used in the statement.")),
                    Paragraph(Text("For the normalized four-form operator F, the Ward contractions recover the bracket Gram operator as (8/88941)(F + (325/8)Id)(F − (3/8)Id). Equal Gram operators give an isometry T relating the two adjoints. The cyclic pairings make T commute with the commutator of the first bracket actions. The mixed operator is invertible on the two adjoint images and the common kernel, so the commutator identity gives commutation with every wedge action. In dimension at least three this forces T to be scalar, and preservation of the bilinear form gives the two possible signs."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("c48-mixed-operator-fourth-trace"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/StateField/C48MixedPrimarySpectrum.mixedOperator_fourth_trace"),
                H("Fourth trace of the mixed operator"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let P and R be complex spaces of dimensions 42,987,519 and 8,463,511,703,277. On P take a symmetric nondegenerate bilinear form s, and on R take a bilinear form t. Let B and D be the alternating products into P and R and assume the Ward contractions in the Lean statement. The trace of the fourth power of the mixed operator on the exterior square of P is 305910442629721163390625 / 4096.")),
                    Paragraph(Text("The Ward decomposition gives the two adjoint images and the common kernel. The dimension of the exterior square is the binomial coefficient dim(P) choose 2, so the common kernel has dimension 915,499,818,703,125. The trace is computed by conjugating the fourth power to the three blocks, where the mixed operator acts by 8375/8, 325/8, and −3/8."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("c48-cube-twisted-cube-trace-difference"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/StateField/C48MixedPrimarySpectrum.cubeTrace_sub_twistedCubeTrace"),
                H("Difference of the cube and twisted cube traces"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Under the same Ward and dimension hypotheses, also assume s(B(a∧x), y) = s(a, B(x∧y)) and the mixed commutator factorization through −W. Choose any basis of P and its s-dual basis. The transfer K on P⊗P sums the tensor products of the bracket actions in these two bases. The ordinary contraction is represented by the trace of K to the fourth power. The crossed contraction inserts the factor flip into that trace. Their difference is 305910442629721163390625 / 2048.")),
                    Paragraph(Text("Dual-basis contraction and the skewness of the bracket actions identify the action induced by K on the exterior square with the Ward mixed operator. The normalized alternating section composed with the wedge projection is (Id − F)/2, where F is the factor flip. Cyclicity of the linear trace therefore gives twice the fourth trace on the exterior square."))),
                DescribeRole.Theorem))));
}
