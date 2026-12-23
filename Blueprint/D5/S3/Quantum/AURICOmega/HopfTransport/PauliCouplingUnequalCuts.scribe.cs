using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PauliCouplingUnequalCutsDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/mauhar2017hrepresentation");

    private const string Prefix = "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUnequalCuts.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three binary cuts decide whether a Bell-diagonal law can arise from fixed Pauli marginals.",
        H("The Bell-diagonal region for two prescribed Pauli marginals"),
        Blocks(
            Describe.Lean(DescribeId.Create("unequal-coupling-cuts"),
                DeclarationHandle.Create(Prefix + "exists_coupling_iff_cuts"),
                H("A sharp test for the joint table"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Give the left, right and XOR labels probability laws p, r and q. For each nonidentity "
                    + "label k, let s, t and u be their masses outside the pair consisting of identity and k. "
                    + "A nonnegative joint table with all three specified laws exists precisely when "
                    + "every cut has u between |s − t| and min(s + t, 2 − s − t). "
                    + "Each cut follows by summing the entries of the joint table into four binary outcomes. "
                    + "For sufficiency, eliminate six free cells from the sixteen nonnegativity constraints. "
                    + "The cut and marginal inequalities imply the resulting bounds. Restoring the eliminated "
                    + "cells one at a time recovers a joint table. The criterion is the three-leaf "
                    + "specialization of the cited theorem."))),
                DescribeRole.Theorem)),
        []));
}
