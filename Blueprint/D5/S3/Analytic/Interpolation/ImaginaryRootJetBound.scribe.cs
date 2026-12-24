using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Interpolation;

internal sealed class ImaginaryRootJetBoundDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An ordered imaginary-root residual controls a complex function by its ordinary initial jets on a closed real window.",
        H("Imaginary-root residual and ordinary jet bound"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("imaginary-root-residual-ordinary-jets"),
                DeclarationHandle.Create("D5/S3/Analytic/Interpolation/ImaginaryRootJetBound.factored_residual_jet_bound"),
                H("The exact finite polynomial estimate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
                Blocks(
                    Paragraph(Text("Let T, B and rho be arbitrary real numbers, w any finite ordered list of real roots, N its length, I=[-T,T], and h:R->C of class C^N on I in the ContDiffOn sense. Define rootOperator(I,omega,f)=derivWithin(f,I)-i*omega*f, rootPrefix(I,[],f)=f, and rootPrefix(I,omega::rest,f)=rootPrefix(I,rest,rootOperator(I,omega,f)). Assume |omega|<=B for every listed root and ||rootPrefix(I,w,h)(s)||<=rho for every s in I. For every t in I, ||h(t)|| <= sum_{k<N} |t|^k/k! sum_{j<=k} choose(k,j) B^(k-j)||iteratedDeriv(j,h)(0)|| + rho |t|^N/N!. The derivatives on the right are ordinary real-to-complex derivatives. All zero powers, including 0^0, have value one.")),
                    Paragraph(Text("There is no root ordering, distinctness, separation, Fourier representation or amplitude premise. Repeated nonzero roots allow polynomial times exponential solutions. The empty list gives the residual bound itself. For T<0 there are no evaluation points. For T=0 the estimate is direct: the first jet term is ||h(0)|| when N>0. No identification of singleton within derivatives with ordinary derivatives is asserted. For T>0, zero lies in the interior, and the initial within jets equal the ordinary jets through the required order. For T>0 and a C^N neighborhood of the window, the within factorization agrees on the window with the ordered ordinary factorization; the argument uses that neighborhood only for this interpretation, not as a premise of the estimate. In every nonempty-root case B>=0 follows from the root bounds; a nonempty window and its residual bound imply rho>=0.")),
                    Paragraph(Text("The proof removes the first root, reducing smoothness by one. Along either signed time direction, multiplication by exp(-i*omega*s) preserves the norm and turns the differentiated function into the first factored remainder. Mathlib's image_norm_le_of_norm_deriv_right_le_deriv_boundary compares it with an explicit polynomial primitive. The primitive differentiates with the exact factorial recurrence. An initial jet of the residual g = (D_I−i·omega)h is bounded by the next jet of h plus B times its current jet; Pascal's identity gives the displayed binomial weights. Every private helper is consumed on this proof path.")),
                    Paragraph(Text("De Boor's Divided Differences, section 9, equations (50)-(52), gives the contour and repeated-node divided-difference background for the pure exponential interpretation. The local finite-smoothness residual estimate and its receiving-library implementation are derived here by phase removal and comparison. No literature novelty, optimality, parameter recovery or certified acquisition of derivatives is claimed.")),
                    Paragraph(Text("For a Hermitian d-dimensional generator H, let C_t(X)=exp(itH)Xexp(-itH), and take P and W to be fixed complex-linear endomorphisms of M_d(C). Diagonalizing H in a matrix-unit basis expresses the scalar endomorphism trace Tr_End(P C_t W C_-t) as a complex exponential sum over d^4 ordered quartets, with frequencies (E_a-E_b)-(E_c-E_d) of absolute value at most 4||H|| in the spectral operator norm. Negating a quartet frequency permutes those same labels, so forming an odd difference does not require doubling the root-list size. Once the scalar factorization and residual hypotheses for that same observable are established, the parameter substitution is N=d^4 and B=4||H||. Complex traces and a chosen real readout must retain their distinct correspondence. This paragraph specifies the application bridge; no compiled matrix application or physical realization is asserted."))),
                DescribeRole.Theorem))));
}
