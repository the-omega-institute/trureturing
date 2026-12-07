using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Decoherence;

internal sealed class QubitBathHeatOptimalityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Decoherence/QubitBathHeatOptimality.";
    private static LibraryNoteRef Bravyi => LibraryNoteRef.Create("D5/L/Entropy/bravyi2004compatibility");
    private static LibraryNoteRef Mohammady => LibraryNoteRef.Create("D5/L/Entropy/mohammady2016minimising");
    private static LibraryNoteRef Peres => LibraryNoteRef.Create("D5/L/Resource/peres1996separability");
    private static LibraryNoteRef Horodecki => LibraryNoteRef.Create("D5/L/Resource/horodecki1996separability");
    private static LibraryNoteRef Verstraete => LibraryNoteRef.Create("D5/L/Resource/verstraete2001maximally");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The unitary heat interval and its minimum for a maximally mixed qubit with a qubit bath.",
        H("Heat optimality for a qubit bath"),
        Blocks(
            Describe.Lean(DescribeId.Create("qubit-bath-unitary-heat-interval"),
                DeclarationHandle.Create(Module + "unitary_heat_iff"),
                H("Exact attainable heat interval"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Bravyi),
                Blocks(
                    Paragraph(Text("The system starts maximally mixed and the independent bath has bias r between zero and one and energy gap Δ > 0. With the exact diagonal system target of signed bias s, the attainable heats fill the closed interval from Δ|s|/2 to Δ(r−|s|/2). The interval is empty when |s| > r and collapses when |s| = r.")),
                    Paragraph(Text("Write a, b, c, d for the rank-two projection's diagonal in system-first order. The signed ground biases x and y obey x+y = r(a−d) and x−y = r(b−c), with each diagonal between zero and one. These identities concern populations and allow bath coherence. The converse chooses the even and odd blocks of the projection to be rank one, with first-coordinate weights (1+(x+y)/r)/2 and (1+(x−y)/r)/2. This yields diagonal witnesses for both endpoints and every intermediate heat. At zero bath bias the unitary orbit is the maximally mixed state."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("qubit-bath-minimum-heat-state"),
                DeclarationHandle.Create(Module + "minimumHeatState"),
                H("Matrix of an optimal output"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In basis order 00, 01, 10, 11, the matrix has diagonal entries (1+r)/4, (1−r)/4+s/2, (1−r)/4+(r−s)/2, (1−r)/4. Its only possible off-diagonal entries are w at (01,10) and its conjugate at (10,01)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("qubit-bath-minimum-heat-classification"),
                DeclarationHandle.Create(Module + "minimum_heat_output_iff"),
                H("All outputs at minimum heat"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Mohammady),
                Blocks(
                    Paragraph(Text("For positive r and 0 ≤ s ≤ r, an output lies in the input orbit with system marginal of bias s and heat Δs/2 exactly when it has the displayed matrix form and |w|² = s(r−s)/4. The heat deficit is Δr/2 times (1−a)+d. Equality forces the projection to fix 00 and annihilate 11. The odd-sector projection then has rank one and first-coordinate weight s/r. Conversely, each coherence of the prescribed magnitude gives a rank-two projection and hence an implementing joint unitary.")),
                    Paragraph(Text("In Appendix C.4, Theorem C.2 of Mohammady, Mohseni and Omar concerns the errors attained by sequential swaps and entanglement of evolved input eigenvectors. Here the output is the joint mixed state at a continuously specified system bias."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("qubit-bath-minimum-heat-separability"),
                DeclarationHandle.Create(Module + "minimum_heat_separable_iff"),
                H("Separable and entangled optimal outputs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Peres, Horodecki, Verstraete),
                Blocks(
                    Paragraph(Text("All optimal outputs at the same bias have the same separability status. Separability is equivalent to positivity after transposing the bath, and to 4s(r−s) ≤ 1−r². The transposed 00–11 block yields the determinant bound. For the converse, a four-phase average of product positives preserves the middle coherence and the missing diagonal weights are nonnegative.")),
                    Paragraph(Text("The endpoints s=0 and s=r give product outputs, and equality in the determinant bound is separable. For a pure bath, r=1, every strict interior target has entangled optimizers. The threshold for any entanglement on the doubled-spectrum orbit is r>1/√2 by the fixed-spectrum optimization of Verstraete, Audenaert and De Moor. The determinant condition specifies which prescribed biases attain entangled minimum-heat states."))),
                DescribeRole.Theorem))));
}
