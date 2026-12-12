using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.QuantumChannels;

internal sealed class ReferenceFullSupportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create()
    {
        var theoremId = DescribeId.Create("reference-factorization-of-zero-wrong-sign");
        return DocumentDefinition.Create(ScribeNode.Create(
            "For one fixed selected operation and a full-support spectator, "
            + "zero summed wrong-sign weight on three probes forces identity transport on the reference.",
            H("Full-support reference calibration"),
            Blocks(Describe.Lean(
                theoremId,
                DeclarationHandle.Create(
                    "D5/S3/Quantum/QuantumChannels/ReferenceFullSupport.reference_factorization_of_zero_wrong_sign"),
                H("Reference factorization from three zero wrong-sign weights"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Quantum/watrous2018theory")),
                Blocks(
                    Paragraph(Text(
                        "Fix a finite Kraus family on a spectator space and a complex qubit, "
                        + "with the reference output aligned to the intended transport. The input "
                        + "and output spectator spaces may differ. Prepare the input spectator "
                        + "with one positive-definite matrix, whose trace is one for a physical density. Each reference probe uses the same "
                        + "selected Kraus family.")),
                    Paragraph(Text(
                        "Use the two computational rays and the plus ray as reference inputs. "
                        + "Pair each unnormalized output with identity on the outgoing spectator "
                        + "and with the corresponding wrong-sign projection on the reference. "
                        + "The theorem assumes the sum of these three trace weights vanishes. "
                        + "It gives a completely positive spectator factor whose tensor product "
                        + "with the reference identity equals the selected matrix map. Trace "
                        + "nonincrease of the selected map implies trace nonincrease of the "
                        + "spectator factor.")),
                    Paragraph(Text(
                        "Diagonalize the input spectator matrix and expand each trace in its "
                        + "eigenbasis and an output spectator basis. Each weight is a sum of "
                        + "squared wrong-sign amplitudes with strictly positive spectator "
                        + "eigenvalues. The two computational probes force all off-diagonal "
                        + "entries in each qubit block to vanish. The plus probe forces its "
                        + "diagonal entries to agree. Reassemble the scalar blocks and undo the "
                        + "spectator basis change. The matrix-unit basis lifts this Kronecker "
                        + "factorization from individual Kraus matrices to the whole linear map.")),
                    Paragraph(Text(
                        "In the folded Bell calibration, the four spectator preparations give a uniform "
                        + "mixture. On the plus probe the controlled phase produces a joint wrong-sign weight of 1/8 "
                        + "in the selected Bell label and 361/5200 with the additional AB click. "
                        + "A spectator-only flip can pass the reference probes and change the "
                        + "pair readout. The native model must supply the private preparation, "
                        + "fixed selected operation, and regional readout controls."))),
                DescribeRole.Theorem)),
            [DocumentEdge.NarrativeReference.ToDescribe(
                GidRef.Create("D5/S3/Quantum/QuantumChannels/ReferenceFullSupport"), theoremId)]));
    }
}
