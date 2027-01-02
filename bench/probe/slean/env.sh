# env.sh stock|slean : put that toolchain first on PATH
D=/home/user/dl/tc
case $1 in
  stock) export PATH=$D/stock/lean-4.34.1-linux/bin:$PATH ;;
  slean) export PATH=$D/slean/slean-4.34.1-slean.1.31.0-linux/bin:$PATH ;;
esac
