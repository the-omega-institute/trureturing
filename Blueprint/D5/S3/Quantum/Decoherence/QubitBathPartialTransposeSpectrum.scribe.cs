using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Decoherence;

internal sealed class QubitBathPartialTransposeSpectrumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Decoherence/QubitBathPartialTransposeSpectrum.";
    private const string Heat = "D5/S3/Quantum/Decoherence/QubitBathHeatOptimality.";
    private static LibraryNoteRef Bravyi => LibraryNoteRef.Create("D5/L/Entropy/bravyi2004compatibility");
    private static LibraryNoteRef NiuGriffiths => LibraryNoteRef.Create("D5/L/Resource/niugriffiths1999twoqubit");
    private static LibraryNoteRef Verstraete => LibraryNoteRef.Create("D5/L/Resource/verstraete2001maximally");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The partial-transpose spectrum and the attainable negativity at fixed heat for a one-qubit bath.",
        H("Partial transpose and fixed-heat negativity"),
        Blocks(
            Describe.Lean(DescribeId.Create("qubit-bath-bloch-radius"),
                DeclarationHandle.Create(Module + "bathBlochRadius"),
                H("Bath Bloch radius"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a joint state ρ, let Y be twice its bath marginal minus the identity. The radius b is the square root of the sum of the squared real upper-left entry of Y and the squared modulus of its upper-right entry. For a qubit density matrix the eigenvalues of Y are b and −b."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("qubit-bath-partial-transpose-spectrum"),
                DeclarationHandle.Create(Module + "partialTranspose_spectrum"),
                H("Four partial-transpose eigenvalues"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(NiuGriffiths),
                Blocks(
                    Paragraph(Text("Write the joint matrix as ρ = (1−r)I₄/4 + rP/2 for a rank-two orthogonal projection P. Suppose its system marginal is diag((1+s)/2, (1−s)/2). For b the radius of its actual bath marginal, the four eigenvalues after bath transpose are (1 ± √(r²+4sb))/4 and (1 ± √(r²−4sb))/4, counted with multiplicity.")),
                    Paragraph(Text("Center the joint matrix as X = 4ρ−I₄. Conjugating the centered partial transpose by a bath Pauli matrix gives K = 2s Z ⊗ I₂−X. The 2-by-2 adjugate identity and X² = r²I₄ give K² = r²I₄−4s Z ⊗ Y and tr K = tr K³ = 0. The first four traces fix the characteristic polynomial, including repeated or zero roots. The Niu–Griffiths subspace form also leads to the spectrum by diagonalizing two blocks."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("qubit-bath-negativity"),
                DeclarationHandle.Create(Module + "negativity_eq"),
                H("Negativity from the two marginal biases"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Verstraete),
                Blocks(
                    Paragraph(Text("For 0 ≤ r ≤ 1 and s ≥ 0, the doubled-spectrum state is physical and its negativity equals max(0, √(r²+4sb)−1)/4. The other square root is at most one, so the only potentially negative eigenvalue is (1−√(r²+4sb))/4.")),
                    Paragraph(Text("Verstraete, Audenaert and De Moor optimize entanglement over the full fixed-spectrum orbit. This formula evaluates each output with the prescribed system marginal."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("qubit-bath-radius-at-fixed-heat"),
                DeclarationHandle.Create(Module + "bathBlochRadius_heat_iff"),
                H("Exact bath-radius interval at fixed heat"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Bravyi),
                Blocks(
                    Paragraph(Text("For 0 ≤ s ≤ r and gap Δ > 0, let t = r−2Q/Δ be the signed bias measured along the bath energy axis. An output with heat Q and bath radius b is attainable exactly when |t| ≤ b ≤ r−s. The upper bound follows by aligning the bath marginal and using the heat interval in "),
                        Ref(Heat + "unitary_heat_iff"), Text(".")),
                    Paragraph(Text("For the converse, use "), Ref(Heat + "signed_bias_witness"),
                        Text(" to realize system bias s and diagonal bath bias b. A local bath rotation then puts the energy-axis component at t and preserves both the system marginal and bath radius. When b is zero, the prescribed component is zero and the diagonal witness suffices."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("qubit-bath-negativity-at-fixed-heat"),
                DeclarationHandle.Create(Module + "negativity_heat_range"),
                H("Exact negativity interval at fixed heat"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take 0 ≤ s ≤ r ≤ 1 and heat Q in the attainable interval [Δs/2, Δ(r−s/2)] for Δ > 0. Put f(b) = max(0, √(r²+4sb)−1)/4. The exact attainable negativity set is the closed interval [f(|r−2Q/Δ|), f(r−s)]. Every intermediate value is attained because f is continuous and nondecreasing on the available bath-radius interval.")),
                    Paragraph(Text("For r = 1, s = 1/2 and Q = Δ/2, the same heat and target admit both zero negativity and negativity (√2−1)/4."))),
                DescribeRole.Theorem))));
}
