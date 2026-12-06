using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Clock;

internal sealed class VacuumTwoProbePartialTransposeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/Clock/VacuumTwoProbePartialTranspose.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When does a pair of balanced paths driven into a vacuum field give a negative partial transpose?",
        H("Two probes under a common coherent drive"),
        Blocks(
            Node("density", "density", "Normalized coherent-state path output",
                "Each balanced product branch has amplitude one half. A path matrix entry contains the coherent-state attenuation from the squared displacement difference, the imaginary overlap phase b(kj−li), the controlled phase Φ(ij−kl), and the normalization one fourth."),
            Node("negative", "Negative", "A negative measurement direction",
                "A complex vector of four path amplitudes gives a strictly negative real quadratic expectation. For a Hermitian matrix this is equivalent to a negative eigenvalue."),
            Describe.Lean(DescribeId.Create("classification"), DeclarationHandle.Create(Module+"classification"),
                H("Fixed-drive and common-drive thresholds"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Quantum/sugiyama2023gravityuncertainty")),
                Blocks(
                    Paragraph(Text("Let N and M be the two nonnegative vacuum displacement norms squared and let a+ib be their inner product. The Gram condition is a²+b²≤NM. The partial transpose of the complete path output has a negative direction exactly when sin²(Φ/2)+sinh²(a/2)>sinh(N/2)sinh(M/2). Equality permits zero eigenvalues.")),
                    Paragraph(Text("The second-path transpose is the existing bipartite matrix operation. A diagonal phase removes b after transposition. Even and odd combinations of the two reversed bit strings express the expectation of every complex vector as two Hermitian quadratic forms. The proof tests each sector with arbitrary vectors and treats a vanishing diagonal directly. The fixed-scale result reproduces the spectral sign in Sugiyama, Matsumura and Yamamoto, Appendix A.")),
                    Paragraph(Text("Scaling both drive amplitudes by √t multiplies all five model parameters by t. Some positive t gives a negative direction exactly when Φ²+a²>NM. Positive Taylor coefficients of cosh bound the response at every scale when the inequality fails. The first derivatives of sin and sinh at zero supply an interval of weak positive drives when it holds.")),
                    Paragraph(Text("The matrix assumes an initially balanced separable pair, a vacuum mediator, prescribed coherent displacements and deterministic controlled phase. Mapping quadrupole histories into those five parameters is an additional physical calculation. The chamber supplies this application in the section on unequal pulses."))), DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module+name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(body))), DescribeRole.Definition);
}
