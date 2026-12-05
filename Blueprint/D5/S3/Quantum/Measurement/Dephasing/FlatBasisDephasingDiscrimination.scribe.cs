using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Dephasing;

internal sealed class FlatBasisDephasingDiscriminationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Measurement/Dephasing/FlatBasisDephasingDiscrimination.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact discrimination of equiprobable flat-basis inputs under computational-basis pinching.",
        H("Discrimination under flat-basis dephasing"),
        Blocks(
            Paragraph(Text("The physical noise interpolation agrees on these projectors with the depolarizing interpolation studied by Kechrimparis, Singal, Kropf and Bae, Phys. Rev. A 99, 062302 (2019), equations (5) and (6). The matrix proof here identifies this interpolation for actual computational-basis pinching and constructs the attaining measurement.")),
            Theorem("optimal_success", "Optimal discrimination of the commuting spectra",
                "Take a positive dimension d and a real parameter eta at most one. The algebraic weight for a basis outcome j given input a is eta/d plus 1-eta if j=a. The score is the uniform average of the resulting conditional success weights. For every nonnegative column-stochastic measurement array the score is at most 1-eta+eta/d. The identity array has this score. The weights are probabilities for eta in the closed unit interval. Its diagonal terms attain the bound because each column of any competing array sums to one."),
            Theorem("optimal_born_success", "Born-rule discrimination in the common eigenbasis",
                "For a positive dimension d and eta at most one, a family of positive semidefinite complex effects summing to the identity has mean Born score at most 1-eta+eta/d on the commuting spectra. On the closed unit interval for eta this is a discrimination probability. Taking the real diagonals of the effects gives a column-stochastic array with exactly the same score. The rank-one coordinate projectors are positive semidefinite, sum to the identity, and attain the score."),
            Theorem("optimal_dephasing_success", "Optimal discrimination after computational-basis pinching",
                "Let d be positive and eta be at most one. Let U be a square unitary matrix whose entries have squared modulus 1/d. The uniformly distributed input labels are its column projectors. Partial computational-basis pinching sends each column projector P to (1-eta)P + eta I/d. On the closed unit interval this output is a density matrix. For every complex positive measurement summing to the identity the one-copy Born score is bounded by 1-eta+eta/d. The column projectors of U again form a measurement and achieve the bound."),
            Theorem("walsh_eight_optimal_success", "Eight Walsh inputs attain the exact one-copy bound",
                "Take eta at most one and partially pinch the eight normalized Walsh column projectors. Every family of eight positive semidefinite effects summing to the identity has mean Born score at most 1-7 eta/8. For eta in the closed unit interval this is the success probability with equal priors. The Walsh column projectors are positive semidefinite, sum to the identity, and give equality."),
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
