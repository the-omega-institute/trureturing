using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement;

internal sealed class FlatBasisDephasingDiscriminationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Measurement/FlatBasisDephasingDiscrimination.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact discrimination of equiprobable flat-basis inputs under computational-basis pinching.",
        H("Discrimination under flat-basis dephasing"),
        Blocks(
            Theorem("optimal_success", "Optimal discrimination of the commuting spectra",
                "Take a positive dimension d and a real parameter eta at most one. The conditional weight for a basis outcome j given input a is eta/d plus 1-eta if j=a. The score is the uniform average of the resulting conditional success weights. For every nonnegative column-stochastic measurement array the score is at most 1-eta+eta/d. The identity array has this score. Its diagonal terms attain the bound because each column of any competing array sums to one."),
            Theorem("optimal_born_success", "Born-rule discrimination in the common eigenbasis",
                "For a positive dimension d and eta at most one, a family of positive semidefinite complex effects summing to the identity has mean Born score at most 1-eta+eta/d on the commuting spectra. Taking the real diagonals of the effects gives a column-stochastic array with exactly the same score. The rank-one coordinate projectors are positive semidefinite, sum to the identity, and attain the score."),
            Theorem("optimal_dephasing_success", "Optimal discrimination after computational-basis pinching",
                "Let d be positive and eta lie in the closed interval from zero to one. Let U be a square unitary matrix whose entries have squared modulus 1/d. The uniformly distributed input labels are its column projectors. Computational-basis pinching leaves each column projector with diagonal I/d while retaining a multiple 1-eta of the full projector. For every complex positive measurement summing to the identity the one-copy Born score is bounded by 1-eta+eta/d. The column projectors of U again form a measurement and achieve the bound."),
            Theorem("walsh_eight_optimal_success", "Eight Walsh inputs attain the exact one-copy bound",
                "For eta in the closed unit interval, prepare one of the eight normalized Walsh columns with equal prior probability and apply partial computational-basis pinching. Every family of eight positive semidefinite effects summing to the identity succeeds with probability at most 1-7 eta/8. The Walsh column projectors are positive semidefinite, sum to the identity, and give equality."),
            Theorem("walsh_eight_dephased_state", "The eight Walsh outputs share the same diagonal",
                "For any Walsh label a and any real eta, the matrix obtained by partial pinching is (1-eta) times the Walsh column projector plus eta times I/8. The algebraic identity holds outside the physical parameter interval as well. At eta=1 every label gives the same output I/8.")
        ), []));

    private static DocumentBlock Theorem(string name, string title, string prose) => Describe.Lean(
        DescribeId.Create("flat-basis-dephasing-" + name.Replace('_', '-')),
        DeclarationHandle.Create(Prefix + name),
        H(title),
        StatementSource.WithoutFormula(),
        AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))),
        DescribeRole.Theorem);
}
